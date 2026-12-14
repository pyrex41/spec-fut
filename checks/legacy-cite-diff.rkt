#lang racket/base
;; legacy-cite-diff (G2-35′; untrusted harness of Part C of checks/check-postgres.sh).
;;
;;   racket checks/legacy-cite-diff.rkt SCHEMA SHA256 DATABASE CONTRACT CLASSIFY OBLIGATIONS LDIR
;;
;; LDIR is Part L's directory: constraints_pg_legacy.tsv (legacy.rkt --pg), dump/ (the seed's dump,
;; legacy-audit.rkt), constraints.catalog (the PostgreSQL catalog's legacy constraints, "table<TAB>
;; name") and pg-probe.got (the schema-enforced leg's outcomes, the constraint name last).
;;  (1) classifier: for every case of CLASSIFY (checks/legacy/classify.json), compiler/legacy.rkt's
;;      classify-assumption over query-sql-uses equals each hand label;
;;  (2) citation: compiler/legacy-cite.rkt's cite-all over OBLIGATIONS (checks/legacy/obligations.json)
;;      with the dump's audits, written to LDIR/obligations.json; per obligation the cited set (null
;;      when the final run is sat), level, classes and evidence statuses equal its `expect`;
;;  (3) PGS-1: every schema-enforced citation's (table, constraint) is in the catalog and named by a
;;      probe outcome of the schema-enforced leg.
;; Non-vacuity, over the labels: both classes labelled; some labelled citation is schema-enforced,
;; audit-bound, UNKNOWN and decode-guarded, some obligation PASS-bounded, UNKNOWN and FAIL, and one
;; cites exactly one of two candidates and is UNKNOWN (LR-M3's shape).
;; Exit 0 when everything agrees, 1 after printing MISMATCH lines, 2 on a harness error.
(require racket/list racket/string racket/port racket/file json
         "../compiler/legacy.rkt" "../compiler/legacy-cite.rkt")

(define (die fmt . a) (eprintf "legacy-cite-diff: ~a\n" (apply format fmt a)) (exit 2))
(define-values (schema sha db contract-path classify-path obligations-path ldir)
  (let ([v (current-command-line-arguments)])
    (unless (= (vector-length v) 7) (die "usage: legacy-cite-diff.rkt SCHEMA SHA256 DATABASE CONTRACT CLASSIFY OBLIGATIONS LDIR"))
    (apply values (vector->list v))))
(define schema-bytes (call-with-input-file schema port->bytes))
(define contract (call-with-input-file contract-path read-json))
(define classify (call-with-input-file classify-path read-json))
(define obj (call-with-input-file obligations-path read-json))
(define (in-ldir f) (build-path ldir f))
(define mism 0)
(define (mismatch fmt . a) (set! mism (add1 mism)) (printf "MISMATCH ~a\n" (apply format fmt a)))

;; ---- (1) classifier ------------------------------------------------------------
(define-values (tis lrs)
  (load-legacy schema-bytes sha db (hash-set contract 'legacy (append (hash-ref contract 'legacy) (hash-ref obj 'extra_legacy '())))))
(define qs (legacy-q-schema tis))
(define (lr-of id) (or (findf (lambda (l) (equal? (lr-id l) id)) lrs) (die "no entry ~a" id)))
(define seen-classes (make-hash))
(define nlabels
  (for/sum ([c (hash-ref classify 'cases)])
    (define pl (for/hash ([(k v) (in-hash (hash-ref c 'param_lrs (hash)))]) (values (symbol->string k) v)))
    (define uses (query-sql-uses (hash-ref c 'query) qs pl))
    (for/sum ([(id want) (in-hash (hash-ref c 'labels))])
      (hash-set! seen-classes want #t)
      (define got (symbol->string (classify-assumption tis (lr-of (symbol->string id)) uses pl)))
      (unless (equal? got want) (mismatch "classify ~a ~a: expected ~a got ~a" (hash-ref c 'id) id want got))
      1)))
(unless (and (hash-ref seen-classes "in-sql" #f) (hash-ref seen-classes "row-local" #f))
  (die "classify: both classes must be labelled"))

;; ---- (2) citation ----------------------------------------------------------------
(define constraints
  (for/list ([ln (file->lines (in-ldir "constraints_pg_legacy.tsv"))] #:unless (string=? ln ""))
    (string-split ln "\t" #:trim? #f)))
(define doc (cite-all schema-bytes sha db contract obj constraints (in-ldir "dump") "fixture-seed"))
(call-with-output-file (in-ldir "obligations.json") #:exists 'replace (lambda (p) (write-json doc p) (newline p)))
(define entries (for/hash ([e (hash-ref doc 'obligations)]) (values (hash-ref e 'id) e)))
(define statuses (make-hash))
(define levels-seen (make-hash))
(define one-of-two? #f)
(for ([o (hash-ref obj 'obligations)])
  (define id (hash-ref o 'id))
  (define e (hash-ref entries id))
  (define x (hash-ref o 'expect))
  (define fr (hash-ref e 'final_run))
  (define got-cited (if (equal? (hash-ref fr 'result) "sat") 'null (hash-ref fr 'assumes)))
  (unless (equal? got-cited (hash-ref x 'cited)) (mismatch "cite ~a: cited expected ~s got ~s" id (hash-ref x 'cited) got-cited))
  (unless (equal? (hash-ref e 'level) (hash-ref x 'level)) (mismatch "cite ~a: level expected ~a got ~a" id (hash-ref x 'level) (hash-ref e 'level)))
  (hash-set! levels-seen (hash-ref x 'level) #t)
  (unless (equal? (hash-ref e 'classes) (hash-ref x 'classes))
    (mismatch "cite ~a: classes expected ~s got ~s" id (hash-ref x 'classes) (hash-ref e 'classes)))
  (define got-ev (for/hasheq ([a (hash-ref e 'assumes)])
                   (values (string->symbol (hash-ref a 'id)) (hash-ref (hash-ref a 'evidence) 'status))))
  (for ([(_k s) (in-hash (hash-ref x 'evidence))]) (hash-set! statuses s #t))
  (unless (equal? got-ev (hash-ref x 'evidence)) (mismatch "cite ~a: evidence expected ~s got ~s" id (hash-ref x 'evidence) got-ev))
  (when (and (= (length (hash-ref o 'candidates)) 2) (equal? (hash-ref x 'level) "UNKNOWN") (list? (hash-ref x 'cited))
             (= (length (hash-ref x 'cited)) 1))
    (set! one-of-two? #t))
  (unless (equal? (hash-ref e 'label) (format "minimal at bound ~a" (hash-ref o 'bound)))
    (mismatch "cite ~a: label ~s" id (hash-ref e 'label))))
(for ([s '("schema-enforced" "audit-bound" "UNKNOWN" "decode-guarded")])
  (unless (hash-ref statuses s #f) (die "obligations: no ~a citation (vacuous)" s)))
(for ([l '("PASS-bounded" "UNKNOWN" "FAIL")])
  (unless (hash-ref levels-seen l #f) (die "obligations: no ~a obligation (vacuous)" l)))
(unless one-of-two? (die "obligations: no LR-M3-shaped obligation (one of two candidates cited, UNKNOWN)"))

;; ---- (3) PGS-1 ----------------------------------------------------------------------
(define catalog (for/list ([ln (file->lines (in-ldir "constraints.catalog"))] #:unless (string=? ln ""))
                  (string-split ln "\t" #:trim? #f)))
(define probed (for/list ([ln (file->lines (in-ldir "pg-probe.got"))] #:unless (string=? ln ""))
                 (last (string-split ln))))
(define nse
  (for*/sum ([e (hash-ref doc 'obligations)] [a (hash-ref e 'assumes)]
             #:when (equal? (hash-ref (hash-ref a 'evidence) 'status) "schema-enforced"))
    (define cs (hash-ref (hash-ref a 'evidence) 'constraints '()))
    (when (null? cs) (mismatch "PGS-1 ~a ~a: schema-enforced with no constraint" (hash-ref e 'id) (hash-ref a 'id)))
    (for ([c cs])
      (unless (member c catalog)
        (mismatch "PGS-1 ~a ~a: ~a.~a is not in the PG catalog" (hash-ref e 'id) (hash-ref a 'id) (car c) (cadr c)))
      (unless (member (cadr c) probed)
        (mismatch "PGS-1 ~a ~a: ~a is not exercised by the schema-enforced leg" (hash-ref e 'id) (hash-ref a 'id) (cadr c))))
    1))
(printf "legacy-cite-diff: ~a classifier labels, ~a obligations, ~a schema-enforced citations validated\n"
        nlabels (hash-count entries) nse)
(exit (if (zero? mism) 0 1))
