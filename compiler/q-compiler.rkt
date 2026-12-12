#lang rosette
(require json
         racket/match
         racket/string
         racket/list
         racket/file
         racket/runtime-path
         "diagnostics.rkt"
         "q-schema.rkt"
         "q-core.rkt"
         "q-rules.rkt"
         "q-datalog.rkt")

(provide compile-query-entry
         compile-queries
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

;; Selection composition preserves the multiplicity of each surviving row.
;; Keep join, grouping and recursive boundaries opaque.
(define (fuse-selections q)
  (match q
    [(list (and op (or "project" 'project)) cols input)
     (list op cols (fuse-selections input))]
    [(list (and op (or "filter" 'filter)) outer input)
     (match (fuse-selections input)
       [(list (or "filter" 'filter) inner base)
        (list op (list "and" inner outer) base)]
       [base (list op outer base)])]
    [_ q]))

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
    (void (check-query-policy scope spec-ast schema norm-params))
    ;; 2. If an optimized rewrite `opt` is provided, verify policies + Cosette bag equivalence!
    (define opt-ast (hash-ref entry 'opt #f))
    (define checked-ast
      (if opt-ast
          (begin
            (void (check-query-policy scope opt-ast schema norm-params))
            (verify-q-equiv spec-ast opt-ast schema norm-params)
            opt-ast)
          spec-ast))
    (define chosen-ast (fuse-selections checked-ast))
    (unless (equal? chosen-ast checked-ast)
      (void (check-query-policy scope chosen-ast schema norm-params))
      (verify-q-equiv spec-ast chosen-ast schema norm-params))
    (define pg-sql (render-sql-query chosen-ast schema norm-params 'pg))
    (define sqlite-sql (render-sql-query chosen-ast schema norm-params 'sqlite))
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
  (display-to-file (render-sql-ddl schema 'sqlite)
                   (build-path out-dir "schema_sqlite.sql") #:exists 'replace)
  (display-to-file (render-queries-file compiled 'sqlite)
                   (build-path out-dir "queries_sqlite.sql") #:exists 'replace)
  compiled)

(define (json-path? s)
  (and (string? s) (string-suffix? s ".json")))

(define (q-compile-cli)
  (define-values (schema-path queries-path out-dir)
    (match (vector->list (current-command-line-arguments))
      [(list a b c)
       (if (and (json-path? a) (json-path? b))
           (values a b c)
           (values c a b))]
      [(list queries out)
       (values default-schema-path queries out)]
      [other
       (error 'q-compiler "usage: q-compiler.rkt [--json] [<schema.json>] <queries.json> <out-dir>, got ~s" other)]))
  (void (compile-queries schema-path queries-path out-dir)))

(module+ main (run-cli "query-core" q-compile-cli))

(module+ test
  (require rackunit)
  (check-equal? (fuse-selections '(project ("id") (filter a (filter b (scan "t")))))
                '(project ("id") (filter ("and" b a) (scan "t"))))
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
      (check-regexp-match #rx"\\?1" sq-qs))
    (lambda () (delete-directory/files tmp))))
