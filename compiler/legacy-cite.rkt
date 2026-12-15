#lang rosette
;; legacy-cite (G2-35′; G2-DAG-PG row G2-35′, G2-DAG row G2-35 [CRITIC-PATCH C1, C3, C9],
;; G2-DESIGN §4.5, G2S-DAG G2-35 "changed (small)", G2S-DESIGN §4.4 item 4): audit-gated,
;; cumulatively minimised citation of legacy assumptions by Q-IR obligations.
;;
;; An obligation (checks/legacy/obligations.json is the fixture's) is a Q-IR query Q, its params, a
;; claim C over Q's output columns, a bound M and candidate LR ids. It holds under an assumption set
;; S when, for every database of at most M rows per table Q reads and every parameter value, every
;; live output row of Q satisfies C (3VL: only T passes), given that every live row of a table an
;; LR in S speaks about satisfies that LR's predicate (T). The proof is Rosette/Z3 over q-interp
;; under Q-sym (one Q-IR semantics; fixpoints unrolled M times). Legacy refinements are droppable
;; premises, never domain restrictions: the domain is the column types only.
;;
;; Citation (Critic C1). Start from the candidates; if the obligation does not hold under all of
;; them it is FAIL (a counterexample) or UNKNOWN (solver unknown). Otherwise drop the candidates one
;; at a time in the order given, KEEPING each drop that leaves the proof valid (cumulative deletion);
;; then re-verify once with exactly the cited set, and record that final run. The cited set is
;; "minimal at bound M". Drop-one (keeping only individually necessary assumptions) can cite nothing
;; for an obligation that holds under A alone and under B alone; LR-M3 is that obligation.
;;
;; Evidence per cited assumption. Its class is legacy.rkt's classify-assumption over Q's SQL uses.
;;   row-local  decode-guarded: the runtime decoder applies the entry's policy to every row that
;;              reaches the output (G2-DESIGN §4.5).
;;   in-sql     schema-enforced: a target claim, and the entry's PG constraints are in the
;;              generated DDL (the constraints_pg_legacy.tsv legacy.rkt --pg wrote) and exercised by
;;              G2-28′'s schema-enforced leg; check-postgres.sh Part C validates every such citation
;;              against the PostgreSQL catalog and the leg's probe output (PGS-1);
;;              audit-bound: the entry's audit over the tenant's dump counts 0, bound to the dump's
;;              sha256 and the audit time;
;;              UNKNOWN otherwise (an as-is claim is never schema-enforced: the target constraint says
;;              nothing about legacy rows).
;; A `report` entry is never cited (rejected as a candidate). An obligation is PASS-bounded when the
;; final run is unsat and no cited assumption is UNKNOWN, UNKNOWN when one is (never PASS), FAIL on a
;; counterexample. Session: an as-is claim carries "PHP effective session = S0" with status OPEN
;; (G2-DAG OPEN 4); a target claim carries S0-pg, asserted per session by checks/lib-s0-pg.sh, whose
;; enforcement in the executor is a G4 duty.
;; Levels (G2S-DAG G2-35): check-obligation-entry accepts PASS-bounded, FAIL, UNKNOWN and
;; EXPECTED-FAIL (with its witnesses, and only when no cited assumption is UNKNOWN); there is no
;; UNBOUNDED-MODULO-AXIOMS level (Rev1, C1). The full-spec controls INV-M5 and NONDSL-1 belong to
;; G2S-08′, which elaborates the DSL invariants into these entries.
;;
;; tcb-report class: checked. differential checks/check-postgres.sh Part C (checks/legacy-cite-diff.rkt,
;; untrusted: citations, classes, evidence and levels equal the hand labels of
;; checks/legacy/obligations.json, and PGS-1 against the catalog); mutant checks/mutants/LR-M3.patch
;; (drop-one citation); PGS-1.patch (a type-enforced entry called schema-enforced) is killed there too.
;;
;; CLI:
;;   racket compiler/legacy-cite.rkt SCHEMA SHA256 DATABASE CONTRACT OBLIGATIONS CONSTRAINTS DUMP-DIR AT OUT
;;     writes OUT, the obligations document {"obligations": [...]}; DUMP-DIR - for no audits.
(require racket/list racket/string racket/port racket/file racket/set json
         rosette/solver/smt/z3
         "vc-scope.rkt" "q-schema.rkt" "q-interp.rkt" "q-import.rkt"
         (only-in "q-dom.rkt" make-Q-sym)
         (only-in "q-core.rkt" infer-q-schema normalize-params query-referenced-tables)
         "legacy.rkt")
(provide (struct-out obl) load-obligations premise-expr verify-under cite-obligation evidence
         cite-all dataset-sha256 check-obligation-entry levels)

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 15000)))

(define (fail fmt . a) (raise-user-error 'legacy-cite (apply format fmt a)))

;; ---- obligations ------------------------------------------------------------------
;; kind: "as-is" | "target"; param-lrs: hash param -> LR id; candidates: LR ids, in order.
(struct obl (id kind query params param-lrs claim bound candidates) #:transparent)

(define ob-keys '(id kind query params param_lrs claim bound candidates expect))

;; j: the parsed obligations file {"extra_legacy": [...]?, "obligations": [...]}.
(define (load-obligations j lrs)
  (unless (hash? j) (fail "obligations: not an object"))
  (for ([k (hash-keys j)]) (unless (memq k '(extra_legacy obligations)) (fail "obligations: unknown key ~a" k)))
  (define ids (map lr-id lrs))
  (for/list ([o (hash-ref j 'obligations '())])
    (unless (hash? o) (fail "obligation: not an object"))
    (for ([k (hash-keys o)]) (unless (memq k ob-keys) (fail "obligation: unknown key ~a" k)))
    (for ([k '(id kind query params claim bound candidates)])
      (unless (hash-has-key? o k) (fail "obligation: missing key ~a" k)))
    (define id (hash-ref o 'id))
    (unless (member (hash-ref o 'kind) '("as-is" "target")) (fail "~a: kind ~s" id (hash-ref o 'kind)))
    (define m (hash-ref o 'bound))
    (unless (and (exact-integer? m) (<= 1 m 3)) (fail "~a: bound ~s (1..3)" id m))
    (define cands (hash-ref o 'candidates))
    (unless (and (list? cands) (andmap string? cands) (= (length cands) (length (remove-duplicates cands))))
      (fail "~a: candidates ~s" id cands))
    (for ([c cands]) (unless (member c ids) (fail "~a: unknown candidate ~a" id c)))
    (define pl (for/hash ([(k v) (in-hash (hash-ref o 'param_lrs (hash)))])
                 (unless (member v ids) (fail "~a: param_lrs names unknown ~a" id v))
                 (values (symbol->string k) v)))
    (obl id (hash-ref o 'kind) (hash-ref o 'query) (hash-ref o 'params) pl (hash-ref o 'claim) m cands)))

;; ---- premises: an LR row predicate as a Q-IR predicate ---------------------------
;; Only the atoms Q-sym evaluates over cells: or and not is-null not-null, in (int literals),
;; <= >= = != (int literal). Vocab and the decode-side domain atoms are not premises (fail closed:
;; such an entry is not a citation candidate).
(define (premise-expr l p)
  (define (fold op xs) (for/fold ([acc (car xs)]) ([x (cdr xs)]) (list op acc x)))
  (let cp ([p p])
    (case (car p)
      [("or") (fold 'or (map cp (cdr p)))]
      [("and") (fold 'and (map cp (cdr p)))]
      [("not") (list 'not (cp (cadr p)))]
      [("is-null" "not-null") (list (string->symbol (car p)) (cadr p))]
      [("in")
       (unless (and (list? (caddr p)) (andmap exact-integer? (caddr p)))
         (fail "~a: a vocab member list has no Q-sym premise; not a citation candidate" (lr-id l)))
       (list 'in (cadr p) (caddr p))]
      [("<=" ">=" "=" "!=") (list (string->symbol (car p)) (cadr p) (caddr p))]
      [else (fail "~a: ~a has no Q-sym premise; not a citation candidate" (lr-id l) (car p))])))

(define (candidate! l)
  (when (or (lr-info? l) (equal? (lr-policy l) "report")) (fail "~a: a report entry is never cited" (lr-id l)))
  (unless (eq? (lr-kind l) 'row) (fail "~a: only row entries are citation candidates" (lr-id l))))

;; ---- symbolic rows ------------------------------------------------------------------
(define (int-range t)
  (define bits (cadr t))
  (if (caddr t) (values 0 (sub1 (expt 2 bits))) (values (- (expt 2 (sub1 bits))) (sub1 (expt 2 (sub1 bits))))))

;; one row of table t: (values krow domain); cells NULL by a boolean on nullable columns
(define (sym-row ti qt)
  (define dom '())
  (define cells
    (for/list ([c (q-table-cols qt)] [ic (tinfo-cols ti)])
      (define-symbolic* v integer?)
      (define t (imp-col-type ic))
      (case (car t)
        [(int) (define-values (lo hi) (int-range t)) (set! dom (cons (&& (<= lo v) (<= v hi)) dom))]
        [(enum) (set! dom (cons (&& (<= 0 v) (< v (length (cadr t)))) dom))]
        [else (void)])
      (if (imp-col-nullable? ic)
          (let () (define-symbolic* n boolean?) (if n 'null v))
          v)))
  (define-symbolic* mult integer?)
  (values (krow cells mult) (&& (>= mult 0) (=> (> mult 0) (apply && dom)))))

;; a predicate over one tuple of a table's columns, T -> #t (q-interp under D)
(define (holds? D qs t pred tuple params-env)
  (define r (q-interp D (list 'filter pred (list 'scan t)) (hash t (list (krow tuple 1))) qs params-env))
  (> (krow-mult (car r)) 0))

;; ---- verification ---------------------------------------------------------------------
;; -> 'valid | 'invalid | 'unknown, for obligation o under the LR set S (lr structs)
(define (verify-under tis qs o S)
  (define D (make-Q-sym (obl-bound o)))
  (define tables (sort (set->list (query-referenced-tables (obl-query o))) string<?))
  (define norm (normalize-params (obl-params o)))
  (define r
    (fresh-vc
     (verify
      (let* ([penv (for/hash ([p norm])
                     (define-symbolic* pv integer?)
                     (values (car p) pv))]
             [db+dom (for/list ([t tables])
                       (define ti (hash-ref tis t))
                       (define qt (schema-table qs t))
                       (call-with-values (lambda () (for/lists (rows doms) ([_i (in-range (obl-bound o))]) (sym-row ti qt))) list))]
             [db (for/hash ([t tables] [rd db+dom]) (values t (car rd)))]
             [dom (apply && (append* (map cadr db+dom)))]
             [prem (apply &&
                          (for*/list ([l S] [i (lr-insts l)] #:when (member (lr-inst-table i) tables)
                                      [row (hash-ref db (lr-inst-table i))])
                            (=> (> (krow-mult row) 0)
                                (holds? D qs (lr-inst-table i) (premise-expr l (lr-inst-pred i)) (krow-tuple row) (hash)))))]
             [out (q-interp D (obl-query o) db qs penv)]
             [ocols (infer-q-schema (obl-query o) qs (obl-params o))]
             [xs (schema-extend qs (q-table "cite_out" (for/list ([c ocols]) (struct-copy q-col c [check #f] [pk? #f]))))]
             [goal (apply && (for/list ([row out])
                               (=> (> (krow-mult row) 0)
                                   (holds? D xs "cite_out" (obl-claim o) (krow-tuple row) penv))))])
        (assert (=> (&& dom prem) goal))))))
  (cond [(unsat? r) 'valid] [(sat? r) 'invalid] [else 'unknown]))

;; Cumulative deletion, then one re-verify with exactly the cited set.
;; -> (values first-result cited final-result); cited #f when the full set is not valid.
(define (minimise valid? cands)
  (define full (valid? cands))
  (cond
    [(not (eq? full 'valid)) (values full #f full)]
    [else
     (define cited
       (for/fold ([kept cands]) ([a cands])
         (define fewer (remove a kept))
         (if (eq? (valid? fewer) 'valid) fewer kept)))
     (values full cited (valid? cited))]))

;; ---- evidence ------------------------------------------------------------------------
;; constraints: ((lr table name kind) ...), the generated DDL's (constraints_pg_legacy.tsv);
;; audits: hash LR id -> (count . dataset-sha) or #f; at: the audit time.
(define (evidence l o cls constraints audits at db)
  (define mine (filter (lambda (r) (equal? (car r) (lr-id l))) constraints))
  (define a (and audits (hash-ref audits (lr-id l) #f)))
  (define audit-j (and a (hasheq 'count (car a) 'dataset_sha256 (cdr a) 'tenant db 'at at)))
  (cond
    [(eq? cls 'row-local) (hasheq 'status "decode-guarded" 'policy (lr-policy l))]
    [(and (equal? (obl-kind o) "target") (pair? mine))
     (hasheq 'status "schema-enforced"
             'constraints (for/list ([r mine]) (list (cadr r) (caddr r))))]
    [(and a (zero? (car a))) (hasheq 'status "audit-bound" 'audit audit-j)]
    [a (hasheq 'status "UNKNOWN" 'audit audit-j)]
    [else (hasheq 'status "UNKNOWN")]))

(define (session o)
  (if (equal? (obl-kind o) "as-is")
      (hasheq 'assumption "PHP effective session = S0" 'status "OPEN")
      (hasheq 'assumption "session = S0-pg" 'status "asserted" 'by "checks/lib-s0-pg.sh"
              'executor_enforcement "G4")))

(define (result-name r) (case r [(valid) "unsat"] [(invalid) "sat"] [else "unknown"]))

;; one obligation -> its obligations.json entry
(define (cite-obligation tis lrs qs o constraints audits at db)
  (define by-id (for/hash ([l lrs]) (values (lr-id l) l)))
  (define cands (for/list ([c (obl-candidates o)]) (define l (hash-ref by-id c)) (candidate! l) l))
  (define uses (query-sql-uses (obl-query o) qs (obl-param-lrs o)))
  (define-values (full cited final)
    (minimise (lambda (S) (verify-under tis qs o S)) cands))
  (define assumes
    (for/list ([l (or cited '())])
      (define cls (classify-assumption tis l uses (obl-param-lrs o)))
      (hasheq 'id (lr-id l) 'class (symbol->string cls)
              'evidence (evidence l o cls constraints audits at db))))
  (define unknown? (for/or ([a assumes]) (equal? (hash-ref (hash-ref a 'evidence) 'status) "UNKNOWN")))
  (define level
    (cond [(eq? final 'invalid) "FAIL"]
          [(or (eq? final 'unknown) unknown?) "UNKNOWN"]
          [else "PASS-bounded"]))
  (hasheq 'id (obl-id o) 'kind (obl-kind o) 'level level
          'bound (hasheq 'rows_per_table (obl-bound o) 'fixpoint_depth (obl-bound o))
          'label (format "minimal at bound ~a" (obl-bound o))
          'candidates (obl-candidates o)
          'classes (for/hasheq ([l cands])
                     (values (string->symbol (lr-id l))
                             (symbol->string (classify-assumption tis l uses (obl-param-lrs o)))))
          'assumes assumes
          'final_run (hasheq 'assumes (map lr-id (or cited '())) 'result (result-name final))
          'session (session o)))

;; ---- levels (G2S-DAG G2-35) ----------------------------------------------------------
(define levels '("PASS-bounded" "FAIL" "UNKNOWN" "EXPECTED-FAIL"))

;; an entry is well formed: a known level; every assumption has a class and an evidence status in
;; the closed set; an UNKNOWN assumption forces UNKNOWN (never PASS-bounded or EXPECTED-FAIL);
;; EXPECTED-FAIL names its witnesses; the final run is recorded with exactly the cited set.
(define (check-obligation-entry e)
  (define id (hash-ref e 'id "?"))
  (define level (hash-ref e 'level #f))
  (unless (member level levels) (fail "~a: level ~s is not one of ~a" id level levels))
  (define as (hash-ref e 'assumes '()))
  (for ([a as])
    (unless (member (hash-ref a 'class #f) '("row-local" "in-sql")) (fail "~a: assumption class ~s" id (hash-ref a 'class #f)))
    (unless (member (hash-ref (hash-ref a 'evidence (hash)) 'status #f)
                    '("decode-guarded" "schema-enforced" "audit-bound" "UNKNOWN"))
      (fail "~a: evidence status of ~a" id (hash-ref a 'id #f))))
  (when (and (member level '("PASS-bounded" "EXPECTED-FAIL"))
             (for/or ([a as]) (equal? (hash-ref (hash-ref a 'evidence) 'status) "UNKNOWN")))
    (fail "~a: ~a with an UNKNOWN assumption (UNKNOWN is never promoted)" id level))
  (when (equal? level "EXPECTED-FAIL")
    (define w (hash-ref e 'witnesses '()))
    (unless (and (list? w) (pair? w)) (fail "~a: EXPECTED-FAIL without witnesses" id)))
  (unless (equal? (hash-ref (hash-ref e 'final_run (hash)) 'assumes #f) (map (lambda (a) (hash-ref a 'id)) as))
    (fail "~a: the final run is not over exactly the cited set" id))
  #t)

;; ---- dataset hash and the run ------------------------------------------------------------
;; sha256 over "<table>.tsv\0<bytes>\0" for every table file of the dump, in name order
(define (dataset-sha256 dir tis)
  (define bs
    (apply bytes-append
           (for/list ([n (sort (hash-keys tis) string<?)])
             (bytes-append (string->bytes/utf-8 (string-append n ".tsv")) #"\0"
                           (file->bytes (build-path dir (string-append n ".tsv"))) #"\0"))))
  (string-append* (for/list ([b (sha256-bytes bs)]) (string-append (if (< b 16) "0" "") (number->string b 16)))))

(define (cite-all schema-bytes sha db contract obj constraints dump-dir at)
  (define extra (hash-ref obj 'extra_legacy '()))
  (define-values (tis lrs)
    (load-legacy schema-bytes sha db (hash-set contract 'legacy (append (hash-ref contract 'legacy) extra))))
  (define qs (legacy-q-schema tis))
  (define obs (load-obligations obj lrs))
  (define audits
    (and dump-dir
         (let ([h (dataset-sha256 dump-dir tis)])
           (for/hash ([r (audit-dump tis lrs (read-dump-dir dump-dir tis))])
             (values (lr-result-id r) (cons (length (lr-result-violators r)) h))))))
  (define entries (for/list ([o obs]) (cite-obligation tis lrs qs o constraints audits at db)))
  (for-each check-obligation-entry entries)
  (hasheq 'obligations entries))

(module+ main
  (define v (vector->list (current-command-line-arguments)))
  (unless (= (length v) 9)
    (fail "usage: legacy-cite.rkt SCHEMA SHA256 DATABASE CONTRACT OBLIGATIONS CONSTRAINTS DUMP-DIR AT OUT"))
  (define-values (schema sha db contract obligations cons-tsv dump at out) (apply values v))
  (define constraints
    (for/list ([ln (file->lines cons-tsv)] #:unless (string=? ln ""))
      (string-split ln "\t" #:trim? #f)))
  (define doc (cite-all (call-with-input-file schema port->bytes) sha db
                        (call-with-input-file contract read-json) (call-with-input-file obligations read-json)
                        constraints (if (equal? dump "-") #f dump) at))
  (call-with-output-file out #:exists 'replace (lambda (p) (write-json doc p) (newline p))))

;; ---------------------------------------------------------------------------
;; Unit tests (the fixture and PGS-1 run in checks/check-postgres.sh Part C)
;; ---------------------------------------------------------------------------
(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path fixture "test-fixtures/q-import-schema.json")
  (define-runtime-path contract-path "../checks/legacy/contract.json")
  (define bs (call-with-input-file fixture port->bytes))
  (define sha (string-append* (for/list ([b (sha256-bytes bs)]) (string-append (if (< b 16) "0" "") (number->string b 16)))))
  (define contract (call-with-input-file contract-path read-json))
  (define extra (list (hasheq 'id "LR-90" 'kind "row" 'table "issue" 'policy "refuse" 'why "t" 'pred '("<=" "state" 1))))
  (define-values (tis lrs) (load-legacy bs sha "tenant" (hash-set contract 'legacy (append (hash-ref contract 'legacy) extra))))
  (define qs (legacy-q-schema tis))
  (define (lr id) (findf (lambda (l) (equal? (lr-id l) id)) lrs))
  (define (ob query claim cands #:kind [kind "as-is"] #:params [ps '()])
    (obl "t" kind query ps (hash) claim 2 cands))
  (define (cite o [constraints '()] [audits #f])
    (cite-obligation tis lrs qs o constraints audits "t0" "tenant"))
  (define state5 '("project" ("id") ("filter" ("=" "state" 5) ("scan" "issue"))))

  ;; premises: only the Q-sym atoms
  (check-equal? (premise-expr (lr "LR-11") '("in" "state" (1 0))) '(in "state" (1 0)))
  (check-exn #rx"no Q-sym premise" (lambda () (premise-expr (lr "LR-09") '("matches" "default_issue_code" "[A-Z]{1,2}"))))
  (check-exn #rx"never cited" (lambda () (cite (ob state5 #f '("LR-04")))))
  (check-exn #rx"never cited" (lambda () (cite (ob state5 #f '("LR-06")))))
  (check-exn #rx"only row entries" (lambda () (cite (ob state5 #f '("LR-05")))))

  ;; the claim needs an assumption: invalid without, valid with LR-11
  (check-equal? (verify-under tis qs (ob state5 #f '()) '()) 'invalid)
  (check-equal? (verify-under tis qs (ob state5 #f '()) (list (lr "LR-11"))) 'valid)

  ;; LR-M3 (Critic C1): two redundant sufficient assumptions -> exactly one cited, UNKNOWN without audit
  (define e3 (cite (ob state5 #f '("LR-11" "LR-90"))))
  (check-equal? (hash-ref (hash-ref e3 'final_run) 'assumes) '("LR-90"))
  (check-equal? (hash-ref e3 'level) "UNKNOWN")
  (check-equal? (hash-ref (car (hash-ref e3 'assumes)) 'class) "in-sql")
  (check-true (check-obligation-entry e3))
  ;; ... audit-bound with a zero audit, UNKNOWN with a nonzero one
  (check-equal? (hash-ref (cite (ob state5 #f '("LR-11" "LR-90")) '() (hash "LR-90" (cons 0 "h"))) 'level) "PASS-bounded")
  (check-equal? (hash-ref (cite (ob state5 #f '("LR-11" "LR-90")) '() (hash "LR-90" (cons 2 "h"))) 'level) "UNKNOWN")
  ;; target: a generated constraint makes it schema-enforced; an as-is claim never is
  (define cons11 '(("LR-11" "issue" "state__lr11" "check")))
  (define et (cite (ob state5 #f '("LR-11") #:kind "target") cons11))
  (check-equal? (hash-ref et 'level) "PASS-bounded")
  (check-equal? (hash-ref (hash-ref (car (hash-ref et 'assumes)) 'evidence) 'status) "schema-enforced")
  (check-equal? (hash-ref (hash-ref et 'session) 'status) "asserted")
  (define ea (cite (ob state5 #f '("LR-11")) cons11))
  (check-equal? (hash-ref ea 'level) "UNKNOWN")
  (check-equal? (hash-ref (hash-ref ea 'session) 'status) "OPEN")

  ;; C5: a query filtering state = 1 whose claim does not depend on LR-11 cites nothing
  (define e5 (cite (ob '("project" ("id" "state") ("filter" ("=" "state" 1) ("scan" "issue"))) '("=" "state" 1) '("LR-11"))))
  (check-equal? (hash-ref e5 'assumes) '())
  (check-equal? (hash-ref e5 'level) "PASS-bounded")
  (check-equal? (hash-ref (hash-ref e5 'classes) 'LR-11) "in-sql")
  ;; a row-local use is decode-guarded
  (define er (cite (ob '("project" ("id" "state") ("scan" "issue")) '("<=" "state" 1) '("LR-90"))))
  (check-equal? (hash-ref (car (hash-ref er 'assumes)) 'class) "row-local")
  (check-equal? (hash-ref er 'level) "PASS-bounded")
  ;; a target claim with no generated constraint and no audit stays UNKNOWN
  (check-equal? (hash-ref (cite (ob state5 #f '("LR-90") #:kind "target")) 'level) "UNKNOWN")
  ;; FAIL: the claim does not hold even under every candidate
  (check-equal? (hash-ref (cite (ob '("project" ("id") ("filter" ("=" "state" 1) ("scan" "issue"))) #f '("LR-11"))) 'level) "FAIL")

  ;; levels: EXPECTED-FAIL needs witnesses and no UNKNOWN; UNBOUNDED-MODULO-AXIOMS does not exist
  (define (with e k v) (hash-set e k v))
  (check-exn #rx"is not one of" (lambda () (check-obligation-entry (with e5 'level "UNBOUNDED-MODULO-AXIOMS"))))
  (check-exn #rx"without witnesses" (lambda () (check-obligation-entry (with e5 'level "EXPECTED-FAIL"))))
  (check-true (check-obligation-entry (with (with e5 'level "EXPECTED-FAIL") 'witnesses '("w1"))))
  (check-exn #rx"never promoted" (lambda () (check-obligation-entry (with e3 'level "PASS-bounded"))))
  (check-exn #rx"never promoted" (lambda () (check-obligation-entry (with (with e3 'level "EXPECTED-FAIL") 'witnesses '("w")))))
  (check-exn #rx"exactly the cited set" (lambda () (check-obligation-entry (with e3 'final_run (hasheq 'assumes '() 'result "unsat"))))))
