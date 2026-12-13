#lang racket/base
;; pg-typed-diff (G2-21′; untrusted harness of the typed round trip in checks/check-postgres.sh).
;;
;;   racket checks/pg-typed-diff.rkt SCHEMA SHA256 DATABASE OUT-DIR
;;
;; Reads the schema through q-import ONLY (never q-render.rkt), so its expectations are independent
;; of the renderer it checks (QM-10′ changes the renderer and its rendered map together; these do
;; not move). Writes into OUT-DIR:
;;   ranges.expected  one "table<TAB>col__range" line per column whose MySQL range is narrower than
;;                    every PostgreSQL integer type that could hold it as rendered: every unsigned
;;                    int (and unsigned decimal) and every narrow int (tinyint, mediumint), except
;;                    tinyint(1), which the row renders boolean. Sorted.
;;   enums.expected   one "table<TAB>col<TAB>label,label,..." line per enum column, labels in
;;                    declaration order. Sorted.
;;   keycols.expected G2-22b′: one "table<TAB>col__k" line per text column of a primary or unique key
;;                    (the generated key column under the column's collation). Sorted.
;;   keys.expected    G2-22b′: one "table<TAB>name<TAB>p|u<TAB>col,col" line per primary key (named
;;                    <table>_pkey) and unique key, a text column replaced by col__k. Sorted.
;;   probe.sql        a psql script: one row per boundary probe, run inside BEGIN ... ROLLBACK by
;;                    a pg_temp function that returns "<label> ok" or "<label> <SQLSTATE> <constraint>";
;;                    every probe's writes are rolled back (G2-22b′: the keys are rendered, so probes
;;                    must not see each other's rows).
;;   probe.expected   the expected output of probe.sql, in the same order.
;; Probes, per int column (tinyint(1) excluded): lo and hi of the MySQL range are accepted;
;; lo-1 and hi+1 are rejected with 23514 on <col>__range when the column needs one, else 22003
;; (the exact-width types smallint, int, bigint). `int unsigned` also gets 2^31 (accepted).
;; Each probe inserts a full row: every other NOT NULL column gets a valid value by its type.
;; G2-22b′ dup probes, per unique key with one text column: two rows (distinct int primary key) whose
;; text values are 'abc' / 'ABC ' (and 'abc' / 'abd'); expected 23505 on the key exactly when q-coll's
;; coll-key under the column's collation says the values are equal, else ok.
(require racket/list racket/string racket/port racket/file json "../compiler/q-import.rkt"
         (only-in "../compiler/q-coll.rkt" coll-key))

(define (fail fmt . a) (eprintf "pg-typed-diff: ~a\n" (apply format fmt a)) (exit 2))

(define-values (schema sha db out)
  (let ([v (current-command-line-arguments)])
    (unless (= (vector-length v) 4) (fail "usage: pg-typed-diff.rkt SCHEMA SHA256 DATABASE OUT-DIR"))
    (values (vector-ref v 0) (vector-ref v 1) (vector-ref v 2) (vector-ref v 3))))

(define bs (call-with-input-file schema port->bytes))
(define tables (import-schema-bytes bs sha db #f))
(define j (with-input-from-bytes bs read-json))
(define (raw-type t c)
  (for/first ([x (hash-ref (hash-ref (hash-ref j 'tables) (string->symbol t)) 'columns)]
              #:when (equal? (hash-ref x 'name) c))
    (hash-ref x 'type)))
(define (bool-col? t c) (regexp-match? #px"^\\s*tinyint\\(1\\)\\s*$" (string-downcase (raw-type t (imp-col-name c)))))

(define (q s) (format "\"~a\"" s))
(define (lit s) (format "'~a'" (string-replace s "'" "''")))
;; a valid value for any column type (quoted literals, typed by the column)
(define (valid-value c)
  (define t (imp-col-type c))
  (case (car t)
    [(int decimal float) "'0'"]
    [(text) "'a'"]
    [(enum) (lit (car (cadr t)))]
    [(date) "'2000-01-01'"]
    [(datetime timestamp) "'2000-01-01 00:00:00'"]
    [(json) "'{}'"]
    [else (fail "no valid value for ~s" t)]))

(define (mysql-range bits unsigned?)
  (if unsigned? (values 0 (sub1 (expt 2 bits))) (values (- (expt 2 (sub1 bits))) (sub1 (expt 2 (sub1 bits))))))

(define ranges '())
(define enums '())
(define keycols '())
(define keys '())
(define probes '())   ; (label stmt expected) in order
(define ncols 0)

(for ([tb tables])
  (define tn (imp-table-name tb))
  (define cols (imp-table-cols tb))
  ;; G2-22b′ keys and key columns, from q-import's key facts and types alone
  (define (col-of n) (findf (lambda (c) (equal? (imp-col-name c) n)) cols))
  (define (text? n) (eq? (car (imp-col-type (col-of n))) 'text))
  (define in-key (remove-duplicates (append (imp-table-primary tb) (append-map cdr (imp-table-unique tb)))))
  (for ([n in-key] #:when (text? n)) (set! keycols (cons (format "~a\t~a__k" tn n) keycols)))
  (define (kcols ns) (string-join (for/list ([n ns]) (if (text? n) (format "~a__k" n) n)) ","))
  (when (pair? (imp-table-primary tb))
    (set! keys (cons (format "~a\t~a_pkey\tp\t~a" tn tn (kcols (imp-table-primary tb))) keys)))
  (for ([u (imp-table-unique tb)])
    (set! keys (cons (format "~a\t~a\tu\t~a" tn (car u) (kcols (cdr u))) keys))
    (define tcols (filter text? (cdr u)))
    (define pk (imp-table-primary tb))
    (when (and (= (length tcols) 1) (= (length pk) 1) (eq? (car (imp-col-type (col-of (car pk)))) 'int))
      (define tc (car tcols))
      (define coll (imp-col-collation (col-of tc)))
      (for ([pair '(("abc" "ABC ") ("abc" "abd"))])
        (define same? (equal? (coll-key coll (car pair)) (coll-key coll (cadr pair))))
        ;; two rows: the key's columns (text a / b, every other key column valid), distinct primary keys
        (define given (remove-duplicates (append pk (cdr u))))
        (define rest (filter (lambda (o) (and (not (member (imp-col-name o) given)) (not (imp-col-nullable? o)))) cols))
        (define (row i v)
          (format "(~a)" (string-join (append (for/list ([n given])
                                                (cond [(equal? n (car pk)) (lit (number->string i))]
                                                      [(equal? n tc) (lit v)]
                                                      [else (valid-value (col-of n))]))
                                              (map valid-value rest))
                                      ", ")))
        (set! probes (cons (list (format "~a.~a dup ~s/~s" tn (car u) (car pair) (cadr pair))
                                 (format "INSERT INTO ~a (~a) VALUES ~a, ~a" (q tn)
                                         (string-join (map q (append given (map imp-col-name rest))) ", ")
                                         (row 0 (car pair)) (row 1 (cadr pair)))
                                 (if same? (format "23505 ~a" (car u)) "ok"))
                           probes)))))
  (define (insert-with c v)
    (define rest (filter (lambda (o) (and (not (eq? o c)) (not (imp-col-nullable? o)))) cols))
    (format "INSERT INTO ~a (~a) VALUES (~a)" (q tn)
            (string-join (map q (map imp-col-name (cons c rest))) ", ")
            (string-join (cons v (map valid-value rest)) ", ")))
  (for ([c cols])
    (set! ncols (add1 ncols))
    (define cn (imp-col-name c))
    (define t (imp-col-type c))
    (case (car t)
      [(int)
       (unless (bool-col? tn c)
         (define bits (cadr t))
         (define u? (caddr t))
         (define ranged? (or u? (memv bits '(8 24))))
         (when ranged? (set! ranges (cons (format "~a\t~a__range" tn cn) ranges)))
         (define-values (lo hi) (mysql-range bits u?))
         (define bad (if ranged? (format "23514 ~a__range" cn) "22003 -"))
         (define (probe v exp)
           (set! probes (cons (list (format "~a.~a ~a" tn cn v) (insert-with c (lit (number->string v))) exp) probes)))
         (probe lo "ok")
         (probe hi "ok")
         (when (and u? (= bits 32)) (probe (expt 2 31) "ok"))
         (probe (sub1 lo) bad)
         (probe (add1 hi) bad))]
      [(decimal) (when (cadddr t) (set! ranges (cons (format "~a\t~a__range" tn cn) ranges)))]
      [(enum) (set! enums (cons (format "~a\t~a\t~a" tn cn (string-join (cadr t) ",")) enums))]
      [else (void)])))

(make-directory* out)
(define (write-lines name lines)
  (call-with-output-file (build-path out name) #:exists 'replace
    (lambda (o) (for ([l lines]) (write-string l o) (newline o)))))
(write-lines "ranges.expected" (sort ranges string<?))
(write-lines "enums.expected" (sort enums string<?))
(write-lines "keycols.expected" (sort keycols string<?))
(write-lines "keys.expected" (sort keys string<?))
(define ps (reverse probes))
(write-lines "probe.expected" (for/list ([p ps]) (format "~a ~a" (first p) (third p))))
(write-lines "probe.sql"
             (append
              (list "BEGIN;"
                    (string-append
                     "CREATE FUNCTION pg_temp.probe(label text, stmt text) RETURNS text LANGUAGE plpgsql AS $f$\n"
                     "DECLARE c text;\n"
                     "BEGIN\n"
                     "  BEGIN EXECUTE stmt; RAISE SQLSTATE 'P0099';\n"
                     "  EXCEPTION WHEN SQLSTATE 'P0099' THEN RETURN label || ' ok'; END;\n"
                     "EXCEPTION WHEN OTHERS THEN\n"
                     "  GET STACKED DIAGNOSTICS c = CONSTRAINT_NAME;\n"
                     "  RETURN label || ' ' || SQLSTATE || ' ' || coalesce(nullif(c, ''), '-');\n"
                     "END $f$;"))
              (for/list ([p ps]) (format "SELECT pg_temp.probe(~a, $p$~a$p$);" (lit (first p)) (second p)))
              (list "ROLLBACK;")))
(printf "pg-typed-diff: ~a tables, ~a columns, ~a range checks, ~a enums, ~a probes, ~a keys, ~a key columns\n"
        (length tables) ncols (length ranges) (length enums) (length ps) (length keys) (length keycols))
