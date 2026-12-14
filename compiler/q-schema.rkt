#lang racket
(require json racket/match racket/set racket/string (only-in "q-coll.rkt" coll-named))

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
         col-has-tag?
         text-type?
         type-collation
         collated-text-type
         text-domains
         enum-type type-enum-labels)

(struct q-col (name type not-null? tags check pk? domains) #:transparent)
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

;; G2-22b′ (G2-DESIGN §3.3, §1.3): a text column may declare a collation, one of q-coll's named
;; collations. Its type is then the interned symbol text:<collation> (so `eq?` type equality, used by
;; union-all and fixpoint, separates collations); plain `text` keeps its exact (binary) meaning. Equality,
;; DISTINCT, GROUP BY and dedupe of a collated column go through q-coll's key_c (q-dom.rkt).
;; Parameters stay plain `text`: a parameter takes the collation of what it is compared with.
(define (collated-text-type name)
  (string->symbol (format "text:~a" name)))
(define (type-collation t)
  (and (symbol? t)
       (let ([m (regexp-match #px"^text:(.+)$" (symbol->string t))]) (and m (string->symbol (cadr m))))))
(define (text-type? t) (or (eq? t 'text) (and (type-collation t) #t)))

;; G2-24′ (G2-DESIGN §1.2, erratum E-9): an ordered enum column, "type": "enum" with "labels" in
;; declaration order. Its type is the interned symbol enum:<l1>,<l2>,...; a cell is its label (Q-conc)
;; or its declaration index (Q-sym). = compares labels; ORDER BY orders by declaration index (PG: a
;; native enum). Enum is not a parameter type, so a query only projects, compares two enum columns of
;; one type, and orders by it.
(define (enum-type labels)
  (unless (and (list? labels) (pair? labels) (= (length labels) (length (remove-duplicates labels)))
               (andmap (lambda (l) (and (string? l) (regexp-match? #px"^[A-Za-z0-9_]+$" l))) labels))
    (error 'q-schema "enum labels must be a non-empty list of distinct [A-Za-z0-9_]+ strings: ~s" labels))
  (string->symbol (string-append "enum:" (string-join labels ","))))
(define (type-enum-labels t)
  (and (symbol? t)
       (let ([m (regexp-match #px"^enum:(.+)$" (symbol->string t))]) (and m (string-split (cadr m) ",")))))

;; Text domains a column may declare (G2-DESIGN §1.3): `ascii` (printable U+0020..U+007E),
;; `ascii_alnum` ([0-9A-Za-z], implies ascii), `no_ctl` (no code point below U+0020) and
;; `opaque_store` (storage only: q-rules rejects any compare, dedupe or group on it).
(define text-domains '(ascii ascii_alnum no_ctl opaque_store))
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
  (define raw-type (hash-ref j 'type (lambda () (error 'q-schema "column ~a missing type" name))))
  (define type (if (equal? raw-type "enum") (enum-type (hash-ref j 'labels #f)) (parse-q-type raw-type)))
  ;; G2-20: nullable columns (3VL). `not_null` is a JSON boolean, default true;
  ;; a context key (any `<x>-key` tag, G2-27) must be NOT NULL (non-interference
  ;; reads it as a value).
  (define not-null? (hash-ref j 'not_null #t))
  (define tags (hash-ref j 'tags '()))
  (unless (and (list? tags) (andmap (lambda (t) (and (string? t) (set-member? allowed-tags t))) tags))
    (error 'q-schema "invalid tags ~s on column ~a" tags name))
  (define pk? (and (hash-ref j 'primary_key #f) #t))
  ;; A primary key must be NOT NULL: PostgreSQL/MySQL force it, SQLite's INTEGER
  ;; PRIMARY KEY turns a NULL into a rowid, so a nullable PK has no shared meaning.
  (unless (or (eq? not-null? #t)
              (and (eq? not-null? #f) (not (ormap (lambda (t) (regexp-match? key-tag-rx t)) tags)) (not pk?)))
    (error 'q-schema "column ~a: not_null must be true or false, and true on a context key or primary key" name))
  (define check (parse-check (hash-ref j 'check #f) type name))
  (define coll (hash-ref j 'collation #f))
  (define doms (hash-ref j 'domains '()))
  (when (and (or coll (pair? doms)) (not (eq? type 'text)))
    (error 'q-schema "column ~a: collation and domains apply to text columns only" name))
  (unless (or (not coll) (string? coll)) (error 'q-schema "column ~a: collation must be a string" name))
  (when coll (coll-named coll))
  (unless (and (list? doms) (andmap (lambda (d) (and (string? d) (memq (string->symbol d) text-domains))) doms))
    (error 'q-schema "column ~a: domains must be a list of ~a" name text-domains))
  (define domains (sort (remove-duplicates (map string->symbol doms)) symbol<?))
  (when (and (memq 'opaque_store domains) pk?)
    (error 'q-schema "column ~a: an opaque_store column cannot be a primary key" name))
  (q-col name (if coll (collated-text-type coll) type) not-null? (remove-duplicates tags) check pk? domains))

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
  ;; G2-22b′: a collated column c renders a generated key column c__k on PostgreSQL.
  (for ([c cols] #:when (type-collation (q-col-type c)))
    (when (member (format "~a__k" (q-col-name c)) col-names)
      (error 'q-schema "table ~a: column ~a__k clashes with the key column of ~a" name (q-col-name c) (q-col-name c))))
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
  ;; G2-20: not_null false parses as a nullable column; a non-boolean not_null,
  ;; or a nullable context key (tenant or project), is still rejected.
  (define (one-col c)
    (parse-q-schema (hasheq 'context (hasheq 'tenant (hasheq 'param "tenant_id" 'type "int" 'tag "tenant-key")
                                             'project (hasheq 'param "req_project" 'type "int" 'tag "project-key"))
                            'tables (list (hasheq 'name "t" 'columns (list c))))))
  (define (nn? c) (q-col-not-null? (car (q-table-cols (car (q-schema-tables (one-col c)))))))
  (check-false (nn? (hasheq 'name "x" 'type "int" 'not_null #f)))
  (check-true (nn? (hasheq 'name "x" 'type "int")))
  (for ([bad (list (hasheq 'name "x" 'type "int" 'not_null 0)
                   (hasheq 'name "x" 'type "int" 'not_null "false")
                   (hasheq 'name "x" 'type "int" 'not_null (json-null))
                   (hasheq 'name "x" 'type "int" 'not_null #f 'tags '("tenant-key"))
                   (hasheq 'name "x" 'type "int" 'not_null #f 'tags '("project-key"))
                   (hasheq 'name "x" 'type "int" 'not_null #f 'primary_key #t))])
    (check-exn #rx"not_null must be true or false" (lambda () (one-col bad))))
  (check-exn #rx"invalid table identifier"
             (lambda ()
               (parse-q-schema
                (hasheq 'tables (list (hasheq 'name "accounts; DROP TABLE accounts"
                                              'columns (list (hasheq 'name "x" 'type "int")))))))))
