#lang racket
;; G2-24′ pagination legs (G2-DAG-PG row G2-24′), untrusted harness: renders a corpus's schema and
;; queries through q-render.rkt only (no policy: the base leg runs q-compiler, whose q-rules include
;; order-total and the keyset lemma; a mutant leg must reach the database even when the lemma
;; would reject the mutated lowering).
;;   racket checks/qpage.rkt render SCHEMA QUERIES OUT   -> OUT/schema_pg.sql, OUT/queries_pg.sql and,
;;                                                         unless the schema is PG-only (an enum or a
;;                                                         collated column), the SQLite pair
(require json racket/file racket/string racket/list
         "../compiler/q-schema.rkt"
         (only-in "../compiler/q-core.rkt" normalize-params)
         (only-in "../compiler/q-render.rkt" render-sql-ddl render-sql-query))

(define (pg-only? schema)
  (for*/or ([t (q-schema-tables schema)] [c (q-table-cols t)])
    (and (or (type-collation (q-col-type c)) (type-enum-labels (q-col-type c))) #t)))

(define (render schema-path queries-path out)
  (define schema (load-q-schema schema-path))
  (define entries (hash-ref (call-with-input-file queries-path read-json) 'queries))
  (make-directory* out)
  (for ([d (if (pg-only? schema) '(pg) '(pg sqlite))])
    (display-to-file (render-sql-ddl schema d) (build-path out (format "schema_~a.sql" d)) #:exists 'replace)
    (display-to-file
     (string-join
      (for/list ([e entries])
        (define ps (normalize-params (hash-ref e 'params '())))
        (format "-- name: ~a\n-- params: ~a\n~a;\n" (hash-ref e 'name)
                (if (null? ps) "none" (string-join (for/list ([p ps]) (format "~a:~a" (car p) (cdr p))) ","))
                (render-sql-query (hash-ref e 'spec) schema ps d)))
      "\n")
     (build-path out (format "queries_~a.sql" d)) #:exists 'replace)))

(module+ main
  (match (vector->list (current-command-line-arguments))
    [(list "render" s q o) (render s q o)]
    [other (error 'qpage "usage: qpage.rkt render SCHEMA QUERIES OUT, got ~s" other)]))
