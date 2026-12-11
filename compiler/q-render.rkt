#lang rosette
;; q-render (G2-21′; G2-DAG-PG row G2-21′, G2-DESIGN §3.1, §6.3): the SQL renderer, split from
;; q-core.rkt. q-core.rkt types and proves; this module only prints SQL.
;;
;; tcb-report class: checked.
;;   differential  checks/check-postgres.sh (the `postgres` flake check): Q-conc == PostgreSQL ==
;;                 SQLite on specs/queries.json and the NULL corpus (checks/qnull), and the typed
;;                 round trip of compiler/test-fixtures/q-import-schema.json (every column renders and
;;                 loads; information_schema.columns equals the rendered map; every `__range` CHECK
;;                 and every boundary probe derived from q-import's types alone, by the untrusted
;;                 harness checks/pg-typed-diff.rkt).
;;   mutant        checks/mutants/QM-10p.patch (QM-10′): `int unsigned` rendered `integer` with no
;;                 `__range` CHECK; the 2^31 boundary row goes red in the round trip.
;;
;; The dialect record keeps pg and sqlite only (Postgres-first, RATIFY 2026-12-11; no MySQL dialect).
;; Typed DDL (render-pg-typed-ddl) is PostgreSQL only: it renders q-import's MySQL column types as
;;   int family   tinyint -> smallint, smallint -> smallint, mediumint -> integer, int -> integer,
;;                bigint -> bigint; unsigned: tinyint -> smallint, smallint -> integer,
;;                mediumint -> integer, int -> bigint, bigint -> numeric(20,0). Every narrow
;;                (tinyint, mediumint) or unsigned column gets CONSTRAINT <col>__range
;;                CHECK (<col> BETWEEN lo AND hi) with the MySQL range. tinyint(1) -> boolean.
;;   decimal(p,s) numeric(p,s); unsigned adds <col>__range CHECK (<col> >= 0)
;;   double/float double precision / real (MySQL's (M,D) storage rounding is not modelled)
;;   char(n), varchar(n) -> varchar(n); tinytext, text, mediumtext, longtext -> text
;;   enum         CREATE TYPE <table>__<col>__enum AS ENUM (labels in declaration order)
;;   date -> date; datetime(fsp) -> timestamp(fsp); timestamp(fsp) -> timestamptz(fsp); json -> jsonb
;; plus NOT NULL. Keys, defaults and identity are not rendered here (G2-22b′ unique keys over `__k`,
;; G2-39′ identity; G3 migration). Collation keys are G2-22b′.
(require racket/match
         racket/string
         racket/list
         "q-schema.rkt"
         (only-in "q-interp.rkt" op-sym assert-concrete-ast! col-index-and-spec join-output-cols
                  resolve-join-col resolve-single-col parse-project-item)
         (only-in "q-core.rkt" normalize-params infer-q-schema)
         (only-in "q-import.rkt" imp-table-name imp-table-cols imp-col-name imp-col-type imp-col-nullable?)
         (prefix-in store: "store-schema.rkt"))

(provide render-sql-ddl
         render-sql-query
         render-pg-typed-ddl
         pg-typed-columns)

(define q-hi (sub1 (expt 2 63)))
(define q-lo (- (expt 2 63)))

;; ---------------------------------------------------------------------------
;; The dialect record: pg and sqlite only.
;; ---------------------------------------------------------------------------
(struct dialect (name types bool-true bool-false param-prefix sum-cast bool-check? store-ddl?))

(define dialects
  (list (dialect 'pg '((int . "BIGINT") (bool . "BOOLEAN") (text . "TEXT")) "TRUE" "FALSE" "$" "BIGINT" #f #t)
        (dialect 'sqlite '((int . "INTEGER") (bool . "INTEGER") (text . "TEXT")) "1" "0" "?" "INTEGER" #t #f)))

(define (dialect-of name)
  (or (findf (lambda (d) (eq? (dialect-name d) name)) dialects)
      (error 'q-render "unsupported SQL dialect: ~s" name)))

(define (sql-type-name type name)
  (cdr (assq type (dialect-types (dialect-of name)))))

(define (render-col-check col-name check)
  (if (not check)
      ""
      (let ([clauses
             (for/list ([op '(min max gt lt)] #:when (hash-has-key? check op))
               (define bound (hash-ref check op))
               (case op
                 [(min) (format "~a >= ~a" col-name bound)]
                 [(max) (format "~a <= ~a" col-name bound)]
                 [(gt) (format "~a > ~a" col-name bound)]
                 [(lt) (format "~a < ~a" col-name bound)]))])
        (format " CHECK (~a)" (string-join clauses " AND ")))))

(define (render-sql-ddl schema name)
  (define d (dialect-of name))
  (define table-ddls
    (for/list ([tbl (q-schema-tables schema)])
      (define tname (q-table-name tbl))
      (unless (valid-ident? tname) (error 'q-render "invalid table name: ~s" tname))
      (define col-defs
        (for/list ([c (q-table-cols tbl)])
          (define cname (q-col-name c))
          (unless (valid-ident? cname) (error 'q-render "invalid column name: ~s" cname))
          (string-append
           "  " cname " " (sql-type-name (q-col-type c) name)
           (if (q-col-not-null? c) " NOT NULL" "")
           (if (q-col-pk? c) " PRIMARY KEY" "")
           (if (and (dialect-bool-check? d) (eq? (q-col-type c) 'bool))
               (format " CHECK (~a IN (0, 1))" cname)
               "")
           (render-col-check cname (q-col-check c)))))
      (format "CREATE TABLE IF NOT EXISTS ~a (\n~a\n);\n"
              tname
              (string-join col-defs ",\n"))))
  (string-append
   (apply string-append table-ddls)
   (if (dialect-store-ddl? d)
       (string-append "\n" store:schema)
       "")))

(define (render-param-token idx name)
  (format "~a~a" (dialect-param-prefix (dialect-of name)) idx))

(define (render-sql-lit v name)
  (cond
    [(exact-integer? v)
     (unless (<= q-lo v q-hi) (error 'q-render "integer literal out of range: ~a" v))
     (~a v)]
    [(boolean? v)
     (define d (dialect-of name))
     (if v (dialect-bool-true d) (dialect-bool-false d))]
    [else (error 'q-render "runtime string literals must be bind parameters, got: ~s" v)]))

(define (render-sql-expr expr param-idx-map dialect resolve-sql-col)
  (match expr
    [(? boolean? b) (render-sql-lit b dialect)]
    [(? exact-integer? n) (render-sql-lit n dialect)]
    [(list (app op-sym 'param) name _type)
     (define n (if (symbol? name) (symbol->string name) name))
     (render-param-token (hash-ref param-idx-map n) dialect)]
    ['null "NULL"]
    [(list (app op-sym (and o (or 'is-null 'not-null))) a)
     (format "(~a IS ~aNULL)" (render-sql-expr a param-idx-map dialect resolve-sql-col) (if (eq? o 'is-null) "" "NOT "))]
    [(list (app op-sym 'in) a (? list? ms))
     (format "(~a IN (~a))" (render-sql-expr a param-idx-map dialect resolve-sql-col)
             (string-join (for/list ([m ms]) (render-sql-expr m param-idx-map dialect resolve-sql-col)) ", "))]
    [(list (app op-sym 'not) a)
     (format "(NOT ~a)" (render-sql-expr a param-idx-map dialect resolve-sql-col))]
    [(list (app op-sym 'and) a b)
     (format "(~a AND ~a)"
             (render-sql-expr a param-idx-map dialect resolve-sql-col)
             (render-sql-expr b param-idx-map dialect resolve-sql-col))]
    [(list (app op-sym 'or) a b)
     (format "(~a OR ~a)"
             (render-sql-expr a param-idx-map dialect resolve-sql-col)
             (render-sql-expr b param-idx-map dialect resolve-sql-col))]
    [(list (app op-sym op) a b)
     #:when (memq op '(= != < <= > >=))
     (define sql-op (if (eq? op '!=) "<>" (symbol->string op)))
     (format "(~a ~a ~a)"
             (render-sql-expr a param-idx-map dialect resolve-sql-col)
             sql-op
             (render-sql-expr b param-idx-map dialect resolve-sql-col))]
    [ref (resolve-sql-col ref)]))

(define (render-sql-query q schema params dialect)
  (void (dialect-of dialect))
  (assert-concrete-ast! q)
  (define norm-params (normalize-params params))
  ;; Full schema & type check before emitting a single byte of SQL.
  (void (infer-q-schema q schema norm-params))
  (define param-idx-map
    (for/hash ([p norm-params] [i (in-naturals 1)])
      (values (car p) i)))
  (define alias-counter (box 0))
  (define (fresh-alias prefix)
    (define n (unbox alias-counter))
    (set-box! alias-counter (add1 n))
    (format "_~a~a" prefix n))
  (define ctes (box '()))
  (define (add-cte! name col-names base-sql step-sql)
    (set-box! ctes (append (unbox ctes) (list (list name col-names base-sql step-sql)))))

  (define (join-col-sql-map lcols rcols lalias ralias)
    (define out-cols (join-output-cols lcols rcols))
    (define nleft (length lcols))
    (for/hash ([oc out-cols] [i (in-naturals)])
      (if (< i nleft)
          (values (q-col-name oc) (format "~a.~a" lalias (q-col-name (list-ref lcols i))))
          (values (q-col-name oc) (format "~a.~a" ralias (q-col-name (list-ref rcols (- i nleft))))))))

  (define (render-source node cur-schema)
    (match node
      [(list (app op-sym 'scan) tbl)
       (values tbl (q-table-cols (schema-table cur-schema tbl)))]
      [(list (app op-sym 'fixpoint) name base step)
       (define-values (sql cols) (render-node node cur-schema))
       ;; fixpoint hoists itself into CTE `name`, so it can be scanned directly by table name
       (void sql)
       (values name cols)]
      [_
       (define-values (sql cols) (render-node node cur-schema))
       (values (format "(~a)" sql) cols)]))

  (define (render-flat-join kind lhs rhs on-pred maybe-filter maybe-proj cur-schema)
    (define-values (lsrc lcols) (render-source lhs cur-schema))
    (define-values (rsrc rcols) (render-source rhs cur-schema))
    (define lalias (fresh-alias "l"))
    (define ralias (fresh-alias "r"))
    (define out-cols (join-output-cols lcols rcols))
    (define col-map (join-col-sql-map lcols rcols lalias ralias))
    (define on-sql
      (render-sql-expr on-pred param-idx-map dialect
                       (lambda (ref)
                         (define-values (side _idx c) (resolve-join-col ref lcols rcols))
                         (format "~a.~a" (if (eq? side 'left) lalias ralias) (q-col-name c)))))
    (define where-sql
      (if maybe-filter
          (format " WHERE ~a"
                  (render-sql-expr maybe-filter param-idx-map dialect
                                   (lambda (ref)
                                     (define-values (_ c) (resolve-single-col ref out-cols))
                                     (hash-ref col-map (q-col-name c)))))
          ""))
    (define-values (select-list final-cols)
      (if maybe-proj
          (let ([specs (for/list ([it maybe-proj])
                         (define-values (idx c) (parse-project-item it out-cols))
                         (cons (q-col-name (list-ref out-cols idx)) c))])
            (values (string-join
                     (for/list ([s specs])
                       (format "~a AS ~a" (hash-ref col-map (car s)) (q-col-name (cdr s))))
                     ", ")
                    (map cdr specs)))
          (values (string-join
                   (for/list ([oc out-cols])
                     (format "~a AS ~a" (hash-ref col-map (q-col-name oc)) (q-col-name oc)))
                   ", ")
                  out-cols)))
    (values (format "SELECT ~a FROM ~a AS ~a ~a JOIN ~a AS ~a ON ~a~a"
                    select-list lsrc lalias (if (eq? kind 'left-join) "LEFT" "INNER") rsrc ralias on-sql where-sql)
            final-cols))

  (define (render-node node cur-schema)
    (match node
      [(list (app op-sym 'scan) tbl)
       (define cols (q-table-cols (schema-table cur-schema tbl)))
       (values (format "SELECT ~a FROM ~a" (string-join (map q-col-name cols) ", ") tbl)
               cols)]
      ;; Flat join forms keep recursive CTE references directly in FROM/JOIN (no subquery).
      [(list (app op-sym 'project) items (list (app op-sym (and k (or 'join 'left-join))) lhs rhs on-pred))
       (render-flat-join k lhs rhs on-pred #f items cur-schema)]
      [(list (app op-sym 'project) items (list (app op-sym 'filter) fpred (list (app op-sym (and k (or 'join 'left-join))) lhs rhs on-pred)))
       (render-flat-join k lhs rhs on-pred fpred items cur-schema)]
      [(list (app op-sym 'filter) fpred (list (app op-sym (and k (or 'join 'left-join))) lhs rhs on-pred))
       (render-flat-join k lhs rhs on-pred fpred #f cur-schema)]
      [(list (app op-sym (and k (or 'join 'left-join))) lhs rhs on-pred)
       (render-flat-join k lhs rhs on-pred #f #f cur-schema)]
      [(list (app op-sym 'filter) pred (list (app op-sym 'scan) tbl))
       (define cols (q-table-cols (schema-table cur-schema tbl)))
       (define pred-sql
         (render-sql-expr pred param-idx-map dialect
                          (lambda (ref)
                            (define-values (_ c) (resolve-single-col ref cols))
                            (q-col-name c))))
       (values (format "SELECT ~a FROM ~a WHERE ~a"
                       (string-join (map q-col-name cols) ", ")
                       tbl
                       pred-sql)
               cols)]
      [(list (app op-sym 'filter) pred rel)
       (define-values (sub-sql cols) (render-node rel cur-schema))
       (define alias (fresh-alias "f"))
       (define pred-sql
         (render-sql-expr pred param-idx-map dialect
                          (lambda (ref)
                            (define-values (_ c) (resolve-single-col ref cols))
                            (format "~a.~a" alias (q-col-name c)))))
       (values (format "SELECT ~a FROM (~a) AS ~a WHERE ~a"
                       (string-join (for/list ([c cols]) (format "~a.~a" alias (q-col-name c))) ", ")
                       sub-sql
                       alias
                       pred-sql)
               cols)]
      [(list (app op-sym 'project) items (list (app op-sym 'scan) tbl))
       (define cols (q-table-cols (schema-table cur-schema tbl)))
       (define specs (for/list ([it items])
                       (define-values (idx c) (parse-project-item it cols))
                       (cons (q-col-name (list-ref cols idx)) c)))
       (values (format "SELECT ~a FROM ~a"
                       (string-join
                        (for/list ([s specs])
                          (define src (car s))
                          (define dst (q-col-name (cdr s)))
                          (if (equal? src dst) src (format "~a AS ~a" src dst)))
                        ", ")
                       tbl)
               (map cdr specs))]
      [(list (app op-sym 'project) items (list (app op-sym 'filter) pred (list (app op-sym 'scan) tbl)))
       (define cols (q-table-cols (schema-table cur-schema tbl)))
       (define specs (for/list ([it items])
                       (define-values (idx c) (parse-project-item it cols))
                       (cons (q-col-name (list-ref cols idx)) c)))
       (define pred-sql
         (render-sql-expr pred param-idx-map dialect
                          (lambda (ref)
                            (define-values (_ c) (resolve-single-col ref cols))
                            (q-col-name c))))
       (values (format "SELECT ~a FROM ~a WHERE ~a"
                       (string-join
                        (for/list ([s specs])
                          (define src (car s))
                          (define dst (q-col-name (cdr s)))
                          (if (equal? src dst) src (format "~a AS ~a" src dst)))
                        ", ")
                       tbl
                       pred-sql)
               (map cdr specs))]
      [(list (app op-sym 'project) items rel)
       (define-values (sub-sql cols) (render-node rel cur-schema))
       (define alias (fresh-alias "p"))
       (define specs (for/list ([it items])
                       (define-values (idx c) (parse-project-item it cols))
                       (cons (q-col-name (list-ref cols idx)) c)))
       (values (format "SELECT ~a FROM (~a) AS ~a"
                       (string-join
                        (for/list ([s specs])
                          (format "~a.~a AS ~a" alias (car s) (q-col-name (cdr s))))
                        ", ")
                       sub-sql
                       alias)
               (map cdr specs))]
      [(list (app op-sym 'distinct) rel)
       (define-values (sub-sql cols) (render-node rel cur-schema))
       (define alias (fresh-alias "d"))
       (values (format "SELECT DISTINCT ~a FROM (~a) AS ~a"
                       (string-join (for/list ([c cols]) (format "~a.~a" alias (q-col-name c))) ", ")
                       sub-sql
                       alias)
               cols)]
      [(list (app op-sym 'group-sum) key-cols sum-col alias-name rel)
       (define-values (sub-sql cols) (render-node rel cur-schema))
       (define g-alias (fresh-alias "g"))
       (define key-specs
         (for/list ([k key-cols])
           (define-values (_ c) (col-index-and-spec cols k))
           (struct-copy q-col c [check #f] [pk? #f])))
       (define-values (_ scol) (col-index-and-spec cols sum-col))
       (define sum-cast (dialect-sum-cast (dialect-of dialect)))
       (define key-refs (for/list ([k key-cols]) (format "~a.~a" g-alias k)))
       (define sum-tags (if (col-has-tag? scol "pii") '("pii") '()))
       (values (format "SELECT ~a, CAST(SUM(~a.~a) AS ~a) AS ~a FROM (~a) AS ~a GROUP BY ~a"
                       (string-join key-refs ", ")
                       g-alias sum-col sum-cast alias-name
                       sub-sql g-alias
                       (string-join key-refs ", "))
               (append key-specs (list (q-col alias-name 'int #t sum-tags #f #f))))]
      [(list (app op-sym 'union-all) lhs rhs)
       (define-values (lsql lcols) (render-node lhs cur-schema))
       (define-values (rsql rcols) (render-node rhs cur-schema))
       (define u1 (fresh-alias "u"))
       (define u2 (fresh-alias "u"))
       (define lsel (string-join (for/list ([lc lcols])
                                   (format "~a.~a AS ~a" u1 (q-col-name lc) (q-col-name lc)))
                                 ", "))
       (define rsel (string-join (for/list ([lc lcols] [rc rcols])
                                   (format "~a.~a AS ~a" u2 (q-col-name rc) (q-col-name lc)))
                                 ", "))
       (values (format "SELECT ~a FROM (~a) AS ~a UNION ALL SELECT ~a FROM (~a) AS ~a"
                       lsel lsql u1 rsel rsql u2)
               lcols)]
      [(list (app op-sym 'fixpoint) name base step)
       (define-values (base-sql bcols) (render-node base cur-schema))
       (define ext-schema (schema-extend cur-schema (q-table name bcols)))
       (define-values (step-sql _scols) (render-node step ext-schema))
       (define col-names (map q-col-name bcols))
       (add-cte! name col-names base-sql step-sql)
       (values (format "SELECT ~a FROM ~a" (string-join col-names ", ") name)
               bcols)]))

  (define-values (main-sql _out-cols) (render-node q schema))
  (define cte-list (unbox ctes))
  (if (null? cte-list)
      main-sql
      (let ([cte-defs
             (for/list ([entry cte-list])
               (match-define (list name col-names base-sql step-sql) entry)
               (format "~a(~a) AS (\n  ~a\n  UNION\n  ~a\n)"
                       name
                       (string-join col-names ", ")
                       base-sql
                       step-sql))])
        (format "WITH RECURSIVE ~a\n~a"
                (string-join cte-defs ",\n")
                main-sql))))

;; ---------------------------------------------------------------------------
;; Typed PostgreSQL DDL from q-import types (G2-21′).
;; ---------------------------------------------------------------------------
;; (bits unsigned?) -> (PostgreSQL type, range CHECK?). The CHECK (the MySQL range) is added exactly
;; when the MySQL range is narrower than the PostgreSQL type's; the round trip's probes and expected
;; CHECK set (checks/pg-typed-diff.rkt, from q-import alone) check every row of this table.
(define pg-int-types
  '(((8 #f) "smallint" #t)
    ((8 #t) "smallint" #t)
    ((16 #f) "smallint" #f)
    ((16 #t) "integer" #t)
    ((24 #f) "integer" #t)
    ((24 #t) "integer" #t)
    ((32 #f) "integer" #f)
    ((32 #t) "bigint" #t)
    ((64 #f) "bigint" #f)
    ((64 #t) "numeric(20,0)" #t)))

(define (mysql-int-range bits unsigned?)
  (if unsigned?
      (values 0 (sub1 (expt 2 bits)))
      (values (- (expt 2 (sub1 bits))) (sub1 (expt 2 (sub1 bits))))))

(define (pg-ident! s what)
  (unless (and (string? s) (regexp-match? #px"^[A-Za-z_][A-Za-z0-9_$]*$" s) (<= (string-length s) 63))
    (error 'q-render "~a is not a PostgreSQL identifier of at most 63 bytes: ~s" what s))
  (format "\"~a\"" s))

(define (enum-type-name tname cname) (format "~a__~a__enum" tname cname))
(define (range-name cname) (format "~a__range" cname))
(define (sql-string s) (format "'~a'" (string-replace s "'" "''")))

;; facts: (data_type udt_name character_maximum_length numeric_precision numeric_scale datetime_precision),
;; as information_schema.columns spells them; #f is SQL NULL.
(define (int-facts pg)
  (match pg
    ["smallint" '("smallint" "int2" #f 16 0 #f)]
    ["integer" '("integer" "int4" #f 32 0 #f)]
    ["bigint" '("bigint" "int8" #f 64 0 #f)]
    ["numeric(20,0)" '("numeric" "numeric" #f 20 0 #f)]))

;; (values sql-type facts range) for one column; range is #f or (cons lo hi), where hi #f = unbounded.
(define (pg-column tname c raw)
  (define t (imp-col-type c))
  (match t
    [(list 'int 8 #f) #:when (regexp-match? #px"^\\s*tinyint\\(1\\)\\s*$" (string-downcase raw))
     (values "boolean" '("boolean" "bool" #f #f #f #f) #f)]
    [(list 'int bits unsigned?)
     (define e (assoc (list bits unsigned?) pg-int-types))
     (define-values (lo hi) (mysql-int-range bits unsigned?))
     (values (cadr e) (int-facts (cadr e)) (and (caddr e) (cons lo hi)))]
    [(list 'decimal p s unsigned?)
     (values (format "numeric(~a,~a)" p s) (list "numeric" "numeric" #f p s #f) (and unsigned? (cons 0 #f)))]
    [(list 'float 64 _) (values "double precision" '("double precision" "float8" #f 53 #f #f) #f)]
    [(list 'float 32 _) (values "real" '("real" "float4" #f 24 #f #f) #f)]
    [(list 'text (or "char" "varchar") n)
     (values (format "varchar(~a)" n) (list "character varying" "varchar" n #f #f #f) #f)]
    [(list 'text _ #f) (values "text" '("text" "text" #f #f #f #f) #f)]
    [(list 'enum _)
     (define tn (enum-type-name tname (imp-col-name c)))
     (values (pg-ident! tn "enum type name") (list "USER-DEFINED" tn #f #f #f #f) #f)]
    [(list 'date) (values "date" '("date" "date" #f #f #f 0) #f)]
    [(list 'datetime fsp)
     (values (format "timestamp(~a)" fsp) (list "timestamp without time zone" "timestamp" #f #f #f fsp) #f)]
    [(list 'timestamp fsp)
     (values (format "timestamptz(~a)" fsp) (list "timestamp with time zone" "timestamptz" #f #f #f fsp) #f)]
    [(list 'json) (values "jsonb" '("jsonb" "jsonb" #f #f #f #f) #f)]
    [_ (error 'q-render "~a.~a: no PostgreSQL rendering for ~s" tname (imp-col-name c) t)]))

;; tables: q-import imp-tables; raw-type: (table-name column-name) -> the source MySQL type string.
(define (render-pg-typed-ddl tables raw-type)
  (define types
    (for*/list ([tb tables] [c (imp-table-cols tb)] #:when (eq? (car (imp-col-type c)) 'enum))
      (format "CREATE TYPE ~a AS ENUM (~a);\n"
              (pg-ident! (enum-type-name (imp-table-name tb) (imp-col-name c)) "enum type name")
              (string-join (map sql-string (cadr (imp-col-type c))) ", "))))
  (define tbls
    (for/list ([tb tables])
      (define tname (imp-table-name tb))
      (define defs
        (for/list ([c (imp-table-cols tb)])
          (define cname (imp-col-name c))
          (define q (pg-ident! cname "column name"))
          (define-values (ty _facts range) (pg-column tname c (raw-type tname cname)))
          (string-append
           "  " q " " ty
           (if (imp-col-nullable? c) "" " NOT NULL")
           (cond
             [(not range) ""]
             [(cdr range) (format " CONSTRAINT ~a CHECK (~a BETWEEN ~a AND ~a)"
                                  (pg-ident! (range-name cname) "range constraint name") q (car range) (cdr range))]
             [else (format " CONSTRAINT ~a CHECK (~a >= ~a)"
                           (pg-ident! (range-name cname) "range constraint name") q (car range))]))))
      (format "CREATE TABLE ~a (\n~a\n);\n" (pg-ident! tname "table name") (string-join defs ",\n"))))
  (string-append (apply string-append types) (apply string-append tbls)))

;; The rendered map: one row per column, (table column data_type udt_name char_len num_prec num_scale
;; dt_prec is_nullable), every cell a string, SQL NULL as "-".
(define (pg-typed-columns tables raw-type)
  (for*/list ([tb tables] [c (imp-table-cols tb)])
    (define tname (imp-table-name tb))
    (define-values (_ty facts _range) (pg-column tname c (raw-type tname (imp-col-name c))))
    (append (list tname (imp-col-name c))
            (for/list ([f facts]) (if f (~a f) "-"))
            (list (if (imp-col-nullable? c) "YES" "NO")))))

;; ---------------------------------------------------------------------------
;; Unit Tests (the rendering tests moved from q-core.rkt with the renderer)
;; ---------------------------------------------------------------------------

(module+ test
  (require rackunit racket/runtime-path racket/port json
           (only-in "q-import.rkt" import-schema-bytes))
  (define-runtime-path schema-path "../specs/q-schema.json")
  (define s (load-q-schema schema-path))
  (define params '(("tenant_id" "int")))
  (define q-spec
    '(project ("id" "balance")
       (filter (and (= "tenant_id" (param "tenant_id" "int")) (= "frozen" 0))
               (scan "accounts"))))

  ;; q-core test 6. SQL rendering uses positional parameters ($1 / ?1) and never interpolates strings
  (define pg-sql (render-sql-query q-spec s params 'pg))
  (define sq-sql (render-sql-query q-spec s params 'sqlite))
  (check-regexp-match #rx"\\$1" pg-sql)
  (check-regexp-match #rx"\\?1" sq-sql)
  (check-exn exn:fail? (lambda () (render-sql-query '(filter (= "owner_email" "a@b.c") (scan "accounts")) s '() 'pg)))

  ;; q-core test 8 (rendering half). Entry points accept already-normalized params.
  (check-regexp-match #rx"\\$1" (render-sql-query q-spec s (normalize-params params) 'pg))

  ;; The dialect record keeps pg and sqlite only.
  (check-exn #rx"unsupported SQL dialect" (lambda () (render-sql-query q-spec s params 'mysql)))
  (check-exn #rx"unsupported SQL dialect" (lambda () (render-sql-ddl s 'mysql)))

  ;; q-core test 10 (rendering half). G2-20: nullable DDL, IS [NOT] NULL, IN with NULL, LEFT JOIN.
  (define-runtime-path qnull-path "../checks/qnull/schema.json")
  (define ns (load-q-schema qnull-path))
  (define (items p) `(project ("id") (filter (and (= "tenant_id" (param "tenant_id" "int")) ,p) (scan "items"))))
  (define ti '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "items")))
  (define tt '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "tags")))
  (define lj `(left-join ,ti ,tt (= (col "r" "item_id") (col "l" "id"))))
  (check-regexp-match #rx"owner INTEGER,\n" (render-sql-ddl ns 'sqlite))
  (check-regexp-match #rx"\\(owner IN \\(1, NULL\\)\\)" (render-sql-query (items '(in "owner" (1 null))) ns params 'pg))
  (check-regexp-match #rx"\\(label IS NOT NULL\\)" (render-sql-query (items '(not-null "label")) ns params 'sqlite))
  (check-regexp-match #rx"LEFT JOIN .* WHERE \\(_r1.id IS NULL\\)"
                      (render-sql-query `(project ("id") (filter (is-null "r_id") ,lj)) ns params 'pg))

  ;; Typed DDL over the q-import fixture.
  (define-runtime-path fixture-path "test-fixtures/q-import-schema.json")
  (define bs (call-with-input-file fixture-path port->bytes))
  (define sha (string-append* (for/list ([b (sha256-bytes bs)]) (string-append (if (< b 16) "0" "") (number->string b 16)))))
  (define tables (import-schema-bytes bs sha "tenant" #f))
  (define j (with-input-from-bytes bs read-json))
  (define (raw-type t c)
    (hash-ref (findf (lambda (x) (equal? (hash-ref x 'name) c))
                     (hash-ref (hash-ref (hash-ref j 'tables) (string->symbol t)) 'columns))
              'type))
  (define ddl (render-pg-typed-ddl tables raw-type))
  (define (col-def t c)
    (cadr (or (regexp-match (pregexp (format "CREATE TABLE \"~a\" \\([^;]*\n  \"~a\" ([^\n]*?),?\n" t c)) ddl)
              (list #f #f))))
  (check-equal? (col-def "issue" "proj_seq_num")
                "bigint CONSTRAINT \"proj_seq_num__range\" CHECK (\"proj_seq_num\" BETWEEN 0 AND 4294967295)")
  (check-equal? (col-def "issue" "status")
                "smallint CONSTRAINT \"status__range\" CHECK (\"status\" BETWEEN -128 AND 127)")
  (check-equal? (col-def "issue" "small_code") "smallint")
  (check-equal? (col-def "issue" "mid_code")
                "integer CONSTRAINT \"mid_code__range\" CHECK (\"mid_code\" BETWEEN 0 AND 16777215)")
  (check-equal? (col-def "issue" "seq_num") "integer NOT NULL")
  (check-equal? (col-def "jobs" "id")
                "numeric(20,0) NOT NULL CONSTRAINT \"id__range\" CHECK (\"id\" BETWEEN 0 AND 18446744073709551615)")
  (check-equal? (col-def "project" "show_issue_lessons_learned") "boolean NOT NULL")
  (check-equal? (col-def "project" "megawatts") "numeric(5,1)")
  (check-equal? (col-def "project" "completion") "double precision")
  (check-equal? (col-def "project" "ratio") "real")
  (check-equal? (col-def "issue" "uuid") "varchar(36)")
  (check-equal? (col-def "issue" "notes") "text")
  (check-equal? (col-def "issue" "created") "timestamp(0)")
  (check-equal? (col-def "issue" "modified") "timestamptz(0)")
  (check-equal? (col-def "issue" "synced_at") "timestamp(6)")
  (check-equal? (col-def "webhook_events" "payload") "jsonb")
  (check-equal? (col-def "jobs" "status") "\"jobs__status__enum\" NOT NULL")
  (check-regexp-match #rx"CREATE TYPE \"jobs__status__enum\" AS ENUM \\('pending', 'processing', 'completed'\\);" ddl)
  ;; every type precedes every table
  (check-true (< (car (last (regexp-match-positions* #rx"CREATE TYPE" ddl)))
                 (car (car (regexp-match-positions* #rx"CREATE TABLE" ddl)))))
  (define m (pg-typed-columns tables raw-type))
  (check-equal? (length m) 47)
  (check-equal? (assoc "proj_seq_num" (map cdr (filter (lambda (r) (equal? (car r) "issue")) m)))
                '("proj_seq_num" "bigint" "int8" "-" "64" "0" "-" "YES"))
  ;; no identifier longer than 63 bytes is silently truncated
  (check-exn #rx"at most 63 bytes" (lambda () (pg-ident! (make-string 64 #\a) "x"))))
