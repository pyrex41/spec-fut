#lang rosette
(require json
         racket/match
         racket/string
         racket/list
         racket/file
         racket/runtime-path
         racket/port
         "diagnostics.rkt"
         "q-schema.rkt"
         "q-core.rkt"
         "q-render.rkt"
         (only-in "q-import.rkt" import-schema-bytes)
         "q-rules.rkt"
         "q-datalog.rkt"
         (only-in "q-interp.rkt" op-sym))

(provide compile-query-entry
         compile-queries
         compile-pg-typed
         elaborate-query-entry)

(define-runtime-path default-schema-path "../specs/q-schema.json")
(define-runtime-path default-queries-path "../specs/queries.json")

(define (elaborate-query-entry entry schema)
  (define kind (hash-ref entry 'kind "rel"))
  (match kind
    ["rel"
     (hash-ref entry 'spec (lambda () (error 'q-compiler "query entry missing spec")))]
    ["datalog"
     (define rules (hash-ref entry 'rules (lambda () (error 'q-compiler "datalog query missing rules"))))
     (define goal (hash-ref entry 'goal (lambda () (error 'q-compiler "datalog query missing goal"))))
     (define proj (hash-ref entry 'project #f))
     (elaborate-datalog rules goal schema proj)]
    [_ (error 'q-compiler "unknown query kind: ~s" kind)]))

(define (compile-query-entry entry schema)
  (unless (hash? entry) (error 'q-compiler "query entry must be a JSON object"))
  (define name (hash-ref entry 'name (lambda () (error 'q-compiler "query entry missing name"))))
  (unless (valid-ident? name)
    (error 'q-compiler "invalid query name: ~s" name))
  (define scope (hash-ref entry 'scope (lambda () (error 'q-compiler "query ~a missing scope" name))))
  (define params (hash-ref entry 'params '()))
  (parameterize ([current-transition name])
    (define norm-params (normalize-params params))
    (define spec-ast (elaborate-query-entry entry schema))
    ;; 1. Check Rule:No-PII-Leak, Rule:Tenant-Isolation, and schema typing on spec
    (void (check-query-policy scope spec-ast schema norm-params #:refined (params-refined params)))
    ;; 2. If an optimized rewrite `opt` is provided, verify policies + Cosette bag equivalence!
    (define opt-ast (hash-ref entry 'opt #f))
    (when (and opt-ast (memq (op-sym (car spec-ast)) '(order-by limit keyset)))
      (error 'q-compiler "~a: an ordered query has no `opt` (bag equivalence ignores order; G2-24′)" name))
    (define chosen-ast
      (if opt-ast
          (begin
            (void (check-query-policy scope opt-ast schema norm-params #:refined (params-refined params)))
            (verify-q-equiv spec-ast opt-ast schema norm-params)
            opt-ast)
          spec-ast))
    (define pg-sql (render-sql-query chosen-ast schema norm-params 'pg))
    ;; G2-22b′: SQLite collation is unsupported, so a schema with a collated column renders PG only
    (define sqlite-sql (and (not (schema-collated? schema)) (render-sql-query chosen-ast schema norm-params 'sqlite)))
    (hasheq 'name name
            'scope scope
            'params norm-params
            'ast chosen-ast
            'pg pg-sql
            'sqlite sqlite-sql)))

(define (format-params-header norm-params)
  (if (null? norm-params)
      "none"
      (string-join (for/list ([p norm-params]) (format "~a:~a" (car p) (cdr p))) ",")))

(define (render-queries-file compiled dialect)
  (string-join
   (for/list ([q compiled])
     (format "-- name: ~a\n-- params: ~a\n~a;\n"
             (hash-ref q 'name)
             (format-params-header (hash-ref q 'params))
             (hash-ref q dialect)))
   "\n"))

(define (compile-queries schema-path queries-path out-dir)
  (define schema (load-q-schema schema-path))
  (define raw (call-with-input-file queries-path read-json))
  (unless (hash? raw) (error 'q-compiler "queries file must be a JSON object"))
  (define entries (hash-ref raw 'queries (lambda () (error 'q-compiler "queries file missing queries list"))))
  (unless (and (list? entries) (pair? entries))
    (error 'q-compiler "queries must be a non-empty list"))
  (define names (map (lambda (e) (and (hash? e) (hash-ref e 'name #f))) entries))
  (unless (= (length names) (length (remove-duplicates names)))
    (error 'q-compiler "duplicate query name in queries file"))
  (define compiled (for/list ([e entries]) (compile-query-entry e schema)))
  (make-directory* out-dir)
  (display-to-file (render-sql-ddl schema 'pg)
                   (build-path out-dir "schema_pg.sql") #:exists 'replace)
  (display-to-file (render-queries-file compiled 'pg)
                   (build-path out-dir "queries_pg.sql") #:exists 'replace)
  (unless (schema-collated? schema)
    (display-to-file (render-sql-ddl schema 'sqlite)
                     (build-path out-dir "schema_sqlite.sql") #:exists 'replace)
    (display-to-file (render-queries-file compiled 'sqlite)
                     (build-path out-dir "queries_sqlite.sql") #:exists 'replace))
  compiled)

;; G2-21′: typed PostgreSQL DDL from q-import types. The schema file (schema.json format) is bound
;; to its declared sha256 by q-import; the source MySQL type strings are read from the same bytes
;; (tinyint(1) renders boolean). Writes schema_pg_typed.sql and columns_pg_typed.tsv (the rendered
;; map, one tab-separated line per column, see q-render.rkt pg-typed-columns). Returns the tables.
(define (compile-pg-typed schema-path sha db out-dir)
  (define bs (call-with-input-file schema-path port->bytes))
  (define tables (import-schema-bytes bs sha db #f))
  (define j (with-input-from-bytes bs read-json))
  (define (raw-type t c)
    (define cols (hash-ref (hash-ref (hash-ref j 'tables) (string->symbol t)) 'columns))
    (hash-ref (or (findf (lambda (x) (equal? (hash-ref x 'name #f) c)) cols)
                  (error 'q-compiler "~a.~a: no source type" t c))
              'type))
  (make-directory* out-dir)
  (display-to-file (render-pg-typed-ddl tables raw-type)
                   (build-path out-dir "schema_pg_typed.sql") #:exists 'replace)
  (display-to-file (string-append* (for/list ([r (pg-typed-columns tables raw-type)])
                                     (string-append (string-join r "\t") "\n")))
                   (build-path out-dir "columns_pg_typed.tsv") #:exists 'replace)
  tables)

(define (json-path? s)
  (and (string? s) (string-suffix? s ".json")))

(define (q-compile-cli)
  (define-values (schema-path queries-path out-dir)
    (match (vector->list (current-command-line-arguments))
      [(list "--pg-typed" schema sha db out)
       (void (compile-pg-typed schema sha db out))
       (values #f #f #f)]
      [(list a b c)
       (if (and (json-path? a) (json-path? b))
           (values a b c)
           (values c a b))]
      [(list queries out)
       (values default-schema-path queries out)]
      [other
       (error 'q-compiler "usage: q-compiler.rkt [--json] [<schema.json>] <queries.json> <out-dir> | --pg-typed <schema.json> <sha256> <database> <out-dir>, got ~s" other)]))
  (when schema-path (void (compile-queries schema-path queries-path out-dir))))

(module+ main (run-cli "query-core" q-compile-cli))

(module+ test
  (require rackunit)
  (define-runtime-path fx "test-fixtures/q-import-schema.json")
  (define tmp (make-temporary-file "q-compile~a" 'directory))
  (dynamic-wind
    void
    (lambda ()
      (define compiled (compile-queries default-schema-path default-queries-path tmp))
      (check-equal? (length compiled) 6)
      (for ([f '("schema_pg.sql" "queries_pg.sql" "schema_sqlite.sql" "queries_sqlite.sql")])
        (check-true (file-exists? (build-path tmp f))))
      (define pg-ddl (file->string (build-path tmp "schema_pg.sql")))
      (define sq-ddl (file->string (build-path tmp "schema_sqlite.sql")))
      (define pg-qs (file->string (build-path tmp "queries_pg.sql")))
      (define sq-qs (file->string (build-path tmp "queries_sqlite.sql")))
      (check-regexp-match #rx"BIGINT NOT NULL" pg-ddl)
      (check-regexp-match #rx"CREATE TABLE IF NOT EXISTS leases" pg-ddl)
      (check-regexp-match #rx"CREATE TABLE IF NOT EXISTS ledger_events" pg-ddl)
      (check-regexp-match #rx"INTEGER NOT NULL" sq-ddl)
      (check-regexp-match #rx"WITH RECURSIVE reachable_org" pg-qs)
      (check-regexp-match #rx"WITH RECURSIVE reachable_org" sq-qs)
      (check-regexp-match #rx"\\$1" pg-qs)
      (check-regexp-match #rx"\\?1" sq-qs)
      ;; G2-21′ typed DDL: both files, one map line per fixture column (47), and the sha binding.
      (define typed (build-path tmp "typed"))
      (define fx-sha (let ([bs (call-with-input-file fx port->bytes)])
                       (string-append* (for/list ([b (sha256-bytes bs)])
                                         (string-append (if (< b 16) "0" "") (number->string b 16))))))
      (check-equal? (length (compile-pg-typed fx fx-sha "tenant" typed)) 8)
      ;; 47 columns plus the G2-22b′ key columns issue.uuid__k, issue.name__k and tokens.id__k
      (check-equal? (length (file->lines (build-path typed "columns_pg_typed.tsv"))) 50)
      (check-regexp-match #rx"CREATE TYPE \"issue__lessons_learned__enum\" AS ENUM \\('Yes', 'No'\\);"
                          (file->string (build-path typed "schema_pg_typed.sql")))
      (check-exn #rx"does not match" (lambda () (compile-pg-typed fx (make-string 64 #\0) "tenant" typed))))
    (lambda () (delete-directory/files tmp))))
