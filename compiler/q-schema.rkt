#lang racket
(require json racket/match racket/set)

(provide (struct-out q-col)
         (struct-out q-table)
         (struct-out q-schema)
         valid-ident?
         parse-q-type
         parse-q-schema
         load-q-schema
         schema-table
         schema-extend
         table-col
         table-col-index
         table-tenant-col
         col-has-tag?)

(struct q-col (name type not-null? tags check pk?) #:transparent)
(struct q-table (name cols) #:transparent)
(struct q-schema (tables table-map) #:transparent)

(define sql-reserved
  (set "select" "from" "where" "table" "join" "inner" "left" "right" "outer"
       "union" "all" "group" "order" "by" "null" "not" "and" "or" "distinct"
       "as" "on" "in" "with" "recursive" "check" "primary" "key" "create"
       "insert" "update" "delete" "drop" "values" "set" "into" "case" "when"
       "then" "else" "end" "true" "false"))

(define (valid-ident? s)
  (and (string? s)
       (regexp-match? #px"^[a-z][a-z0-9_]*$" s)
       (not (set-member? sql-reserved s))))

(define (parse-q-type t)
  (match t
    [(or 'int "int") 'int]
    [(or 'bool "bool") 'bool]
    [(or 'text "text") 'text]
    [_ (error 'q-schema "invalid column/parameter type: ~s" t)]))

(define allowed-tags (set "tenant-key" "pii"))

(define (parse-check chk type col-name)
  (cond
    [(not chk) #f]
    [(not (hash? chk)) (error 'q-schema "check constraint for ~a must be an object" col-name)]
    [(not (eq? type 'int)) (error 'q-schema "check constraint only supported on int column ~a" col-name)]
    [else
     (for/hasheq ([(k v) (in-hash chk)])
       (unless (member k '(min max gt lt))
         (error 'q-schema "unsupported check operator ~a on column ~a" k col-name))
       (unless (exact-integer? v)
         (error 'q-schema "check bound ~a on column ~a must be an integer" v col-name))
       (values k v))]))

(define (parse-col j)
  (unless (hash? j) (error 'q-schema "column entry must be an object"))
  (define name (hash-ref j 'name (lambda () (error 'q-schema "column missing name"))))
  (unless (valid-ident? name)
    (error 'q-schema "invalid column identifier: ~s" name))
  (define type (parse-q-type (hash-ref j 'type (lambda () (error 'q-schema "column ~a missing type" name)))))
  (define not-null? (hash-ref j 'not_null #t))
  (unless (eq? not-null? #t)
    (error 'q-schema "column ~a must be NOT NULL for 2-valued q-core logic" name))
  (define tags (hash-ref j 'tags '()))
  (unless (and (list? tags) (andmap (lambda (t) (and (string? t) (set-member? allowed-tags t))) tags))
    (error 'q-schema "invalid tags ~s on column ~a" tags name))
  (define check (parse-check (hash-ref j 'check #f) type name))
  (define pk? (and (hash-ref j 'primary_key #f) #t))
  (q-col name type #t (remove-duplicates tags) check pk?))

(define (parse-table j)
  (unless (hash? j) (error 'q-schema "table entry must be an object"))
  (define name (hash-ref j 'name (lambda () (error 'q-schema "table missing name"))))
  (unless (valid-ident? name)
    (error 'q-schema "invalid table identifier: ~s" name))
  (define cols-raw (hash-ref j 'columns (lambda () (error 'q-schema "table ~a missing columns" name))))
  (unless (and (list? cols-raw) (pair? cols-raw))
    (error 'q-schema "table ~a must declare at least one column" name))
  (define cols (map parse-col cols-raw))
  (define col-names (map q-col-name cols))
  (unless (= (length col-names) (length (remove-duplicates col-names)))
    (error 'q-schema "duplicate column name in table ~a" name))
  (q-table name cols))

(define (parse-q-schema j)
  (unless (hash? j) (error 'q-schema "schema must be a JSON object"))
  (define tables-raw (hash-ref j 'tables (lambda () (error 'q-schema "schema missing tables"))))
  (unless (and (list? tables-raw) (pair? tables-raw))
    (error 'q-schema "schema must define at least one table"))
  (define tables (map parse-table tables-raw))
  (define names (map q-table-name tables))
  (unless (= (length names) (length (remove-duplicates names)))
    (error 'q-schema "duplicate table name in schema"))
  (q-schema tables (for/hash ([t tables]) (values (q-table-name t) t))))

(define (load-q-schema path)
  (parse-q-schema (call-with-input-file path read-json)))

(define (schema-table schema name)
  (hash-ref (q-schema-table-map schema) name
            (lambda () (error 'q-schema "unknown table: ~a" name))))

(define (schema-extend schema tbl)
  (define name (q-table-name tbl))
  (q-schema (append (filter (lambda (t) (not (equal? (q-table-name t) name)))
                            (q-schema-tables schema))
                    (list tbl))
            (hash-set (q-schema-table-map schema) name tbl)))

(define (table-col tbl name)
  (or (findf (lambda (c) (equal? (q-col-name c) name)) (q-table-cols tbl))
      (error 'q-schema "unknown column ~a in ~a" name (q-table-name tbl))))

(define (table-col-index tbl name)
  (or (for/first ([c (q-table-cols tbl)] [i (in-naturals)] #:when (equal? (q-col-name c) name)) i)
      (error 'q-schema "unknown column ~a in ~a" name (q-table-name tbl))))

(define (col-has-tag? col tag)
  (and (member tag (q-col-tags col)) #t))

(define (table-tenant-col tbl)
  (findf (lambda (c) (col-has-tag? c "tenant-key")) (q-table-cols tbl)))

(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path schema-path "../specs/q-schema.json")
  (define s (load-q-schema schema-path))
  (check-equal? (length (q-schema-tables s)) 5)
  (define accts (schema-table s "accounts"))
  (check-equal? (q-col-name (table-tenant-col accts)) "tenant_id")
  (check-true (col-has-tag? (table-col accts "owner_email") "pii"))
  (check-exn #rx"NOT NULL"
             (lambda ()
               (parse-q-schema
                (hasheq 'tables (list (hasheq 'name "bad"
                                              'columns (list (hasheq 'name "x" 'type "int" 'not_null #f))))))))
  (check-exn #rx"invalid table identifier"
             (lambda ()
               (parse-q-schema
                (hasheq 'tables (list (hasheq 'name "accounts; DROP TABLE accounts"
                                              'columns (list (hasheq 'name "x" 'type "int")))))))))
