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
         table-key-col
         schema-context
         schema-table-db
         (struct-out q-context)
         col-has-tag?)

(struct q-col (name type not-null? tags check pk?) #:transparent)
(struct q-table (name cols) #:transparent)
;; dbs: table name -> "tenant" | "fg_config" (G2-27, MD-01). context: scope name -> q-context.
(struct q-schema (tables table-map dbs context) #:transparent)
;; A declared context parameter (G2-27, F7): the request binds `param` of `type`; a column tagged
;; `tag` (#f: none) in a table is that table's non-interference key for the scope.
(struct q-context (name param type tag) #:transparent)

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

(define key-tag-rx #px"^[a-z][a-z0-9]*(-[a-z0-9]+)*-key$")
(define databases '("tenant" "fg_config"))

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

(define (parse-col allowed-tags j)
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

(define (parse-table allowed-tags j)
  (unless (hash? j) (error 'q-schema "table entry must be an object"))
  (define name (hash-ref j 'name (lambda () (error 'q-schema "table missing name"))))
  (unless (valid-ident? name)
    (error 'q-schema "invalid table identifier: ~s" name))
  (define cols-raw (hash-ref j 'columns (lambda () (error 'q-schema "table ~a missing columns" name))))
  (unless (and (list? cols-raw) (pair? cols-raw))
    (error 'q-schema "table ~a must declare at least one column" name))
  (define cols (map (lambda (c) (parse-col allowed-tags c)) cols-raw))
  (define col-names (map q-col-name cols))
  (unless (= (length col-names) (length (remove-duplicates col-names)))
    (error 'q-schema "duplicate column name in table ~a" name))
  (for ([t (remove "pii" allowed-tags)] #:when (> (count (lambda (c) (col-has-tag? c t)) cols) 1))
    (error 'q-schema "table ~a tags more than one column ~a" name t))
  (q-table name cols))

;; "context": {scope: {"param": p, "type": t, "tag"?: "<x>-key"}} (G2-27; G2-DESIGN §3.9).
(define (parse-context j)
  (unless (hash? j) (error 'q-schema "context must be an object"))
  (for/hash ([(k v) (in-hash j)])
    (define name (symbol->string k))
    (unless (and (valid-ident? name) (hash? v))
      (error 'q-schema "invalid context entry ~s" name))
    (define param (hash-ref v 'param #f))
    (define tag (hash-ref v 'tag #f))
    (unless (valid-ident? param) (error 'q-schema "context ~a: invalid param ~s" name param))
    (unless (or (not tag) (and (string? tag) (regexp-match? key-tag-rx tag)))
      (error 'q-schema "context ~a: invalid key tag ~s" name tag))
    (values name (q-context name param (parse-q-type (hash-ref v 'type #f)) tag))))

(define (parse-q-schema j)
  (unless (hash? j) (error 'q-schema "schema must be a JSON object"))
  (define tables-raw (hash-ref j 'tables (lambda () (error 'q-schema "schema missing tables"))))
  (unless (and (list? tables-raw) (pair? tables-raw))
    (error 'q-schema "schema must define at least one table"))
  (define context (parse-context (hash-ref j 'context (hash))))
  (define key-tags (filter values (map q-context-tag (hash-values context))))
  (unless (= (length key-tags) (length (remove-duplicates key-tags)))
    (error 'q-schema "two context entries declare the same key tag"))
  (define tables (map (lambda (t) (parse-table (cons "pii" key-tags) t)) tables-raw))
  (define names (map q-table-name tables))
  (unless (= (length names) (length (remove-duplicates names)))
    (error 'q-schema "duplicate table name in schema"))
  (define dbs
    (for/hash ([t tables-raw])
      (define db (hash-ref t 'database "tenant"))
      (unless (member db databases) (error 'q-schema "table ~a: unknown database ~s" (hash-ref t 'name) db))
      (values (hash-ref t 'name) db)))
  (q-schema tables (for/hash ([t tables]) (values (q-table-name t) t)) dbs context))

(define (load-q-schema path)
  (parse-q-schema (call-with-input-file path read-json)))

(define (schema-table schema name)
  (hash-ref (q-schema-table-map schema) name
            (lambda () (error 'q-schema "unknown table: ~a" name))))

(define (schema-extend schema tbl)
  (define name (q-table-name tbl))
  (struct-copy q-schema schema
               [tables (append (filter (lambda (t) (not (equal? (q-table-name t) name)))
                                       (q-schema-tables schema))
                               (list tbl))]
               [table-map (hash-set (q-schema-table-map schema) name tbl)]))

(define (table-col tbl name)
  (or (findf (lambda (c) (equal? (q-col-name c) name)) (q-table-cols tbl))
      (error 'q-schema "unknown column ~a in ~a" name (q-table-name tbl))))

(define (table-col-index tbl name)
  (or (for/first ([c (q-table-cols tbl)] [i (in-naturals)] #:when (equal? (q-col-name c) name)) i)
      (error 'q-schema "unknown column ~a in ~a" name (q-table-name tbl))))

(define (col-has-tag? col tag)
  (and (member tag (q-col-tags col)) #t))

(define (table-key-col tbl tag)
  (findf (lambda (c) (col-has-tag? c tag)) (q-table-cols tbl)))

(define (schema-context schema scope) (hash-ref (q-schema-context schema) scope #f))

;; #f for a table the schema does not declare (a fixpoint or CTE binding).
(define (schema-table-db schema name) (hash-ref (q-schema-dbs schema) name #f))

(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path schema-path "../specs/q-schema.json")
  (define s (load-q-schema schema-path))
  (check-equal? (length (q-schema-tables s)) 5)
  (define accts (schema-table s "accounts"))
  (check-equal? (q-col-name (table-key-col accts "tenant-key")) "tenant_id")
  (check-equal? (schema-context s "tenant") (q-context "tenant" "tenant_id" 'int "tenant-key"))
  (check-equal? (schema-table-db s "accounts") "tenant")
  (check-false (schema-context s "project"))
  ;; G2-27: key tags come from the context declaration; an undeclared one is refused.
  (define (one-table ctx col [db "tenant"])
    (parse-q-schema (hasheq 'context ctx
                            'tables (list (hasheq 'name "t" 'database db 'columns (list col))))))
  (define pk-ctx (hasheq 'project (hasheq 'param "req_project" 'type "int" 'tag "project-key")))
  (check-equal? (q-col-name (table-key-col (schema-table (one-table pk-ctx (hasheq 'name "pid" 'type "int" 'tags '("project-key"))) "t")
                                           "project-key"))
                "pid")
  (check-exn #rx"invalid tags" (lambda () (one-table (hasheq) (hasheq 'name "x" 'type "int" 'tags '("tenant-key")))))
  (check-exn #rx"invalid key tag" (lambda () (one-table (hasheq 'p (hasheq 'param "x" 'type "int" 'tag "pii")) (hasheq 'name "x" 'type "int"))))
  (check-exn #rx"unknown database" (lambda () (one-table (hasheq) (hasheq 'name "x" 'type "int") "other")))
  (check-equal? (schema-table-db (one-table (hasheq) (hasheq 'name "x" 'type "int") "fg_config") "t") "fg_config")
  (check-exn #rx"more than one column"
             (lambda ()
               (parse-q-schema (hasheq 'context pk-ctx
                                       'tables (list (hasheq 'name "t" 'columns
                                                             (list (hasheq 'name "a" 'type "int" 'tags '("project-key"))
                                                                   (hasheq 'name "b" 'type "int" 'tags '("project-key")))))))))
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
