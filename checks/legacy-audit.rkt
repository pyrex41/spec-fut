#lang racket/base
;; legacy-audit (G2-28′; untrusted harness of Part L of checks/check-postgres.sh).
;;
;;   racket checks/legacy-audit.rkt SCHEMA SHA256 DATABASE CONTRACT SEED OUT-DIR
;;
;; Reads the hand-labelled seed (checks/legacy/seed.tsv; its header comment gives the format),
;; writes OUT-DIR/dump/<table>.tsv (the seed's rows without labels, in the OUTFILE shape, one file
;; per schema and aux table), runs compiler/legacy.rkt's audits over that dump, and compares, per
;; entry, the counted violators with the labels (count and row membership) and every row's decoder
;; outcome with the one the entry's policy names (refuse -> refuse, quarantine -> drop,
;; map_null -> mapped with only NULLs changed, report -> report; a passing row -> keep).
;; Non-vacuity: some counted violator has verdict U (QM-12's row), every column an is-null disjunct
;; names has a clean NULL row (QM-12b's rows), and every entry has a violator and a passing row.
;; The PG expectations of the labels must agree with legacy.rkt's disposition: a 23514/23503 label
;; <=> a check/fk entry whose constraint set equals the labelled names; 22xxx <=> type; none <=> none.
;; Then writes, for the schema-enforced leg:
;;   pg-clean.sql     an INSERT per clean row, schema table order (must all load);
;;   pg-probe.sql     per labelled violator, a pg_temp.probe of its INSERT (as checks/pg-typed-diff.rkt);
;;   pg-probe.expected  "<label> <SQLSTATE> <constraint|->" lines in the same order.
;; Exit 0 when everything agrees, 1 after printing MISMATCH lines, 2 on a harness error.
;; The field unescaping below is the harness's own (it does not call legacy.rkt's reader).
(require racket/list racket/string racket/port racket/file json
         "../compiler/q-import.rkt" "../compiler/legacy.rkt"
         (only-in "../compiler/codec-ref.rkt" dres-kind dres-row))

(define (die fmt . a) (eprintf "legacy-audit: ~a\n" (apply format fmt a)) (exit 2))
(define-values (schema sha db contract-path seed out)
  (let ([v (current-command-line-arguments)])
    (unless (= (vector-length v) 6) (die "usage: legacy-audit.rkt SCHEMA SHA256 DATABASE CONTRACT SEED OUT-DIR"))
    (apply values (vector->list v))))

(define schema-bytes (call-with-input-file schema port->bytes))
(define contract (call-with-input-file contract-path read-json))
(define-values (tis lrs) (load-legacy schema-bytes sha db contract))
(define table-order (map imp-table-name (import-schema-bytes schema-bytes sha db #f)))

;; ---- seed --------------------------------------------------------------------
(define (records s)   ; split at LF not escaped by a backslash
  (let loop ([cs (string->list s)] [cur '()] [acc '()])
    (cond [(null? cs) (reverse (if (null? cur) acc (cons (list->string (reverse cur)) acc)))]
          [(and (char=? (car cs) #\\) (pair? (cdr cs))) (loop (cddr cs) (list* (cadr cs) #\\ cur) acc)]
          [(char=? (car cs) #\newline) (loop (cdr cs) '() (cons (list->string (reverse cur)) acc))]
          [else (loop (cdr cs) (cons (car cs) cur) acc)])))
(define (fields r)    ; split at TAB not escaped; unescape; \N -> 'null
  (let loop ([cs (string->list r)] [cur '()] [acc '()])
    (define (done) (let ([f (list->string (reverse cur))]) (if (equal? f "\\N") 'null (unescape f))))
    (cond [(null? cs) (reverse (cons (done) acc))]
          [(and (char=? (car cs) #\\) (pair? (cdr cs))) (loop (cddr cs) (list* (cadr cs) #\\ cur) acc)]
          [(char=? (car cs) #\tab) (loop (cdr cs) '() (cons (done) acc))]
          [else (loop (cdr cs) (cons (car cs) cur) acc)])))
(define (unescape f)
  (let loop ([cs (string->list f)] [o '()])
    (cond [(null? cs) (list->string (reverse o))]
          [(char=? (car cs) #\\)
           (loop (cddr cs) (cons (case (cadr cs) [(#\t) #\tab] [(#\n) #\newline] [(#\0) #\nul] [else (cadr cs)]) o))]
          [else (loop (cdr cs) (cons (car cs) o))])))

;; per table: list of (label-lrs pg-expect raw-record cells), file order
(define seed-rows (make-hash))
(define cur #f)
(for ([r (records (file->string seed))] #:unless (or (equal? r "") (regexp-match? #px"^#" r)))
  (cond
    [(regexp-match? #px"^@" r)
     (define hs (string-split (substring r 1) "\t" #:trim? #f))
     (define ti (or (hash-ref tis (car hs) #f) (die "seed: unknown table ~a" (car hs))))
     (unless (equal? (cdr hs) (map imp-col-name (tinfo-cols ti))) (die "seed: ~a columns are not the schema order" (car hs)))
     (when (hash-has-key? seed-rows (car hs)) (die "seed: table ~a twice" (car hs)))
     (hash-set! seed-rows (car hs) '())
     (set! cur (car hs))]
    [else
     (unless cur (die "seed: a row before any @table"))
     (define m (regexp-match #px"^(-|LR-[0-9]{2}(?:,LR-[0-9]{2})*)(?:@([0-9A-Z]{5}):([a-z_0-9]+|-))?\t(.*)$" r))
     (unless m (die "seed: bad label in ~s" r))
     (define lrs* (if (equal? (cadr m) "-") '() (string-split (cadr m) ",")))
     (when (and (null? lrs*) (caddr m)) (die "seed: a clean row with a PG expectation"))
     (define cells (fields (list-ref m 4)))
     (unless (= (length cells) (length (tinfo-cols (hash-ref tis cur)))) (die "seed: field count in ~s" r))
     (hash-update! seed-rows cur
                   (lambda (l) (append l (list (list lrs* (and (caddr m) (cons (caddr m) (cadddr m))) (list-ref m 4) cells)))))]))

(make-directory* (build-path out "dump"))
(for ([n (hash-keys tis)])
  (call-with-output-file (build-path out "dump" (string-append n ".tsv")) #:exists 'replace
    (lambda (o) (for ([r (hash-ref seed-rows n '())]) (write-string (caddr r) o) (newline o)))))

;; ---- audits ------------------------------------------------------------------
(define mism 0)
(define (mismatch fmt . a) (set! mism (add1 mism)) (printf "MISMATCH ~a\n" (apply format fmt a)))
(define dump (read-dump-dir (build-path out "dump") tis))
(define (label-of t i) (format "~a#~a" t i))
(define expected-kind (hash "refuse" 'refuse "quarantine" 'drop "map_null" 'mapped "report" 'report))
(define n-u 0)
(define results
  (for/list ([l lrs])
    (with-handlers ([exn:fail? (lambda (e) (mismatch "~a raised: ~a" (lr-id l) (exn-message e)) #f)])
      (car (audit-dump tis (list l) dump)))))
(for ([l lrs] [res results] #:when res)
  (define id (lr-id l))
  (define want
    (sort (for*/list ([(t rows) (in-hash seed-rows)] [(r i) (in-parallel rows (in-naturals))] #:when (member id (car r)))
            (label-of t i))
          string<?))
  (define got (sort (for/list ([v (lr-result-violators res)]) (label-of (verdict-row-table v) (verdict-row-index v))) string<?))
  (unless (= (length want) (length got)) (mismatch "~a count expected ~a got ~a" id (length want) (length got)))
  (unless (equal? want got) (mismatch "~a rows expected ~a got ~a" id want got))
  (when (null? want) (mismatch "~a has no seeded violator (vacuous)" id))
  (unless (> (length (lr-result-rows res)) (length want)) (mismatch "~a has no passing row (vacuous)" id))
  (for ([v (lr-result-rows res)])
    (define bad? (member (label-of (verdict-row-table v) (verdict-row-index v)) want))
    (define k (dres-kind (verdict-row-outcome v)))
    (define wk (if bad? (hash-ref expected-kind (lr-policy l)) 'keep))
    (when (and bad? (eq? (verdict-row-verdict v) 'U)) (set! n-u (add1 n-u)))
    (unless (eq? k wk)
      (mismatch "~a outcome ~a: expected ~a got ~a" id (label-of (verdict-row-table v) (verdict-row-index v)) wk k))
    (when (eq? k 'mapped)
      (define orig (list-ref (hash-ref dump (verdict-row-table v)) (verdict-row-index v)))
      (define m (dres-row (verdict-row-outcome v)))
      (unless (and (hash? m) (for/and ([(c x) (in-hash m)]) (or (equal? x (hash-ref orig c)) (eq? x 'null)))
                   (not (equal? m orig)))
        (mismatch "~a mapped row ~a changes more than NULLs" id (label-of (verdict-row-table v) (verdict-row-index v))))))
  (for ([in (lr-result-inputs res)])
    (printf "legacy-audit: ~a input ~a = ~a\n" id (car in) (cdr in))
    (unless (eq? (cdr in) #t) (mismatch "~a input ~a: the fixture declares the index" id (car in))))
  (printf "legacy-audit: ~a count ~a (~a, ~a)\n" id (length got) (lr-policy l) (lr-pg-disposition tis l)))
(when (zero? n-u) (mismatch "no counted violator has verdict U (QM-12 would be vacuous)"))

;; every column an is-null atom names has a clean NULL row
(for ([e (hash-ref contract 'legacy)] #:when (hash-has-key? e 'pred))
  (define cols (if (hash-has-key? e 'columns)
                   (for/list ([tc (hash-ref e 'columns)]) (string-split tc "."))
                   (list (list (hash-ref e 'table) #f))))
  (for ([tc cols])
    (define t (car tc))
    (define nulls (let walk ([p (hash-ref e 'pred)])
                    (cond [(and (pair? p) (equal? (car p) "is-null")) (list (if (equal? (cadr p) "$col") (cadr tc) (cadr p)))]
                          [(pair? p) (append-map walk (cdr p))]
                          [else '()])))
    (for ([c nulls] #:when (imp-col-nullable? (findf (lambda (x) (equal? (imp-col-name x) c)) (tinfo-cols (hash-ref tis t)))))
      (define idx (for/first ([x (tinfo-cols (hash-ref tis t))] [i (in-naturals)] #:when (equal? (imp-col-name x) c)) i))
      (unless (for/or ([r (hash-ref seed-rows t '())]) (and (null? (car r)) (eq? (list-ref (cadddr r) idx) 'null)))
        (mismatch "~a: no clean row with ~a.~a NULL (QM-12b would be vacuous)" (hash-ref e 'id) t c)))))

;; ---- PG expectations vs legacy.rkt's disposition and constraints ----------------
(define-values (_sql crows) (render-pg-legacy tis lrs))
(for ([l lrs])
  (define id (lr-id l))
  (define states (remove-duplicates
                  (for*/list ([rows (hash-values seed-rows)] [r rows] #:when (and (member id (car r)) (cadr r)))
                    (car (cadr r)))))
  (define want (cond [(null? states) 'none]
                     [(andmap (lambda (s) (member s '("23514" "23503" "23502"))) states)
                      (if (equal? states '("23503")) 'fk 'check)]
                     [(andmap (lambda (s) (regexp-match? #px"^22" s)) states) 'type]
                     [else 'mixed]))
  (define got (lr-pg-disposition tis l))
  (unless (eq? want got) (mismatch "~a PG disposition expected ~a got ~a" id want got))
  (when (memq got '(check fk))
    (define wn (sort (remove-duplicates
                      (for*/list ([(t rows) (in-hash seed-rows)] [r rows] #:when (and (member id (car r)) (cadr r)))
                        (format "~a.~a" t (cdr (cadr r)))))
                     string<?))
    (define gn (sort (for/list ([c crows] #:when (and (equal? (car c) id) (member (cadddr c) '("check" "fk"))))
                       (format "~a.~a" (cadr c) (caddr c)))
                     string<?))
    (unless (equal? wn gn) (mismatch "~a constraints expected ~a got ~a" id wn gn))))
(for ([rows (hash-values seed-rows)] #:when #t [r rows] #:when (cadr r))
  (unless (= (length (car r)) 1) (die "seed: a row with a PG expectation must violate one entry: ~s" (car r))))

;; ---- PG leg files --------------------------------------------------------------
(define (q s) (format "\"~a\"" s))
(define (lit v) (if (eq? v 'null) "NULL" (string-append "'" (string-replace v "'" "''") "'")))
(define (insert t cells)
  (format "INSERT INTO ~a (~a) VALUES (~a)" (q t)
          (string-join (map (lambda (c) (q (imp-col-name c))) (tinfo-cols (hash-ref tis t))) ", ")
          (string-join (map lit cells) ", ")))
(define (write-lines name lines)
  (call-with-output-file (build-path out name) #:exists 'replace
    (lambda (o) (for ([l lines]) (write-string l o) (newline o)))))
(write-lines "pg-clean.sql"
             (for*/list ([t table-order] [r (hash-ref seed-rows t '())] #:when (null? (car r)))
               (string-append (insert t (cadddr r)) ";")))
(define probes
  (for*/list ([t table-order] [(r i) (in-parallel (hash-ref seed-rows t '()) (in-naturals))] #:when (cadr r))
    (list (format "~a ~a" (label-of t i) (car (car r))) (insert t (cadddr r)) (format "~a ~a" (car (cadr r)) (cdr (cadr r))))))
(write-lines "pg-probe.expected" (for/list ([p probes]) (format "~a ~a" (first p) (third p))))
(write-lines "pg-probe.sql"
             (append
              (list "BEGIN;"
                    (string-append
                     "CREATE FUNCTION pg_temp.probe(label text, stmt text) RETURNS text LANGUAGE plpgsql AS $f$\n"
                     "DECLARE c text;\n"
                     "BEGIN\n"
                     "  EXECUTE stmt;\n"
                     "  RETURN label || ' ok';\n"
                     "EXCEPTION WHEN OTHERS THEN\n"
                     "  GET STACKED DIAGNOSTICS c = CONSTRAINT_NAME;\n"
                     "  RETURN label || ' ' || SQLSTATE || ' ' || coalesce(nullif(c, ''), '-');\n"
                     "END $f$;"))
              (for/list ([p probes]) (format "SELECT pg_temp.probe(~a, $p$~a$p$);" (lit (first p)) (second p)))
              (list "ROLLBACK;")))
(define nrows (for/sum ([rows (hash-values seed-rows)]) (length rows)))
(printf "legacy-audit: ~a entries, ~a seed rows (~a clean), ~a U verdicts counted, ~a PG probes, ~a constraints\n"
        (length lrs) nrows (for*/sum ([rows (hash-values seed-rows)] [r rows]) (if (null? (car r)) 1 0))
        n-u (length probes) (length crows))
(exit (if (zero? mism) 0 1))
