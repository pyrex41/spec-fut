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
;;   probe.sql        a psql script: one row per boundary probe, run inside BEGIN ... ROLLBACK by
;;                    a pg_temp function that returns "<label> ok" or "<label> <SQLSTATE> <constraint>".
;;   probe.expected   the expected output of probe.sql, in the same order.
;; Probes, per int column (tinyint(1) excluded): lo and hi of the MySQL range are accepted;
;; lo-1 and hi+1 are rejected with 23514 on <col>__range when the column needs one, else 22003
;; (the exact-width types smallint, int, bigint). `int unsigned` also gets 2^31 (accepted).
;; Each probe inserts a full row: every other NOT NULL column gets a valid value by its type.
(require racket/list racket/string racket/port racket/file json "../compiler/q-import.rkt")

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
(define probes '())   ; (label stmt expected) in order
(define ncols 0)

(for ([tb tables])
  (define tn (imp-table-name tb))
  (define cols (imp-table-cols tb))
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
(define ps (reverse probes))
(write-lines "probe.expected" (for/list ([p ps]) (format "~a ~a" (first p) (third p))))
(write-lines "probe.sql"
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
              (for/list ([p ps]) (format "SELECT pg_temp.probe(~a, $p$~a$p$);" (lit (first p)) (second p)))
              (list "ROLLBACK;")))
(printf "pg-typed-diff: ~a tables, ~a columns, ~a range checks, ~a enums, ~a probes\n"
        (length tables) ncols (length ranges) (length enums) (length ps))
