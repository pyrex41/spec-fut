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
;; plus NOT NULL. G2-22b′: the primary and unique keys, where a text column of a key is replaced by its
;; generated key column <col>__k (below). G2-23′ adds CONSTRAINT <col>__bmp CHECK (no character above
;; U+FFFF) on every utf8mb3 varchar/text column (MySQL 1366, class bad-string) and CONSTRAINT
;; <col>__date CHECK (the MySQL TIMESTAMP range, UTC) on every timestamp column (1292, class
;; bad-date). Defaults, identity and foreign keys are not rendered here (G2-39′ identity; G3 migration).
;;
;; Collation (G2-22b′; G2-DAG-PG row G2-22b′, erratum E-12). q-coll's key_c is the meaning of text
;; equality; on PostgreSQL it is the generated function fg_key_<c> (coll-pg.rkt, the only place a key
;; function is written; check-q-single-semantics.sh greps for a second one). A collated Q-IR text
;; column c that is not opaque_store gets
;;   c__k text COLLATE "C" GENERATED ALWAYS AS (fg_key_<c>(c)) STORED
;; and a primary key on c moves to c__k; every other such column gets an index on c__k. =, != and
;; `in` compare keys (c__k on a base-table scan, fg_key_<c>(e) elsewhere, the parameter keyed too);
;; DISTINCT, GROUP BY and a fixpoint's result dedupe by key (GROUP BY on the key); a deduped
;; collated column shows q-interp's class-rep, MIN(col COLLATE "C"), the code point minimum over the
;; class, so the differential compares raw. G2-24′ orders a collated column by its key (COLLATE "C"), which is
;; for no_ctl text only, and the cross-check measures it. citext is never rendered (G2-DESIGN §3.3).
;; SQLite collation is unsupported: any collated column on the sqlite dialect is an error.
;; G2-26′: (contains e p) renders strpos(<key e>, <key p>) > 0 at the comparison's collation (exact
;; under LR-09; the key's one character per weight rules out a straddling match, QM-16b).
;;
;; Keys: one design. A text column of a key is keyed on its generated <col>__k, which only the typed
;; DDL renders (from the q-import keys, above), since a dtable carries no collation. render-pg-keys
;; (below) renders a dtable schema's keys under the same names (<table>_pkey, the UNIQUE's own name)
;; as ALTER TABLE statements (an FK needs both tables) over int, decimal and date columns, and
;; refuses a text key column. A caller takes a table's keys from one of the two, never both
;; (checks/qstrict.rkt refuses a q-import schema that declares keys).
;;
;; Strict DML (G2-23′; G2-DAG-PG row G2-23′; semantics q-interp.rkt q-dml / q-tx):
;;   render-pg-keys     named PRIMARY KEY, UNIQUE and FOREIGN KEY constraints of a dtable schema, as
;;                      ALTER TABLE statements (int, decimal and date keys; a text key is refused, see
;;                      Keys above)
;;   render-pg-dml      one insert/update statement: every literal is a parameter cast to the
;;                      column's PostgreSQL type WITHOUT a length or precision (CAST($n AS varchar),
;;                      never varchar(n), which truncates silently: QM-06), so the assignment to
;;                      the column applies PG's own length, rounding and range rules
;;   render-pg-tx       a transaction script for checks/q_pg_runner.c --tx: around each statement
;;                      marked `continue` (the op continues after an error: a swallow, or an on arm
;;                      that is neither fail nor abort) SAVEPOINT before, RELEASE on success, and
;;                      ROLLBACK TO + RELEASE when the error's SQLSTATE is a statement class of
;;                      compiler/sql-classes.rktd; any other error, and any error of a `fail`
;;                      statement, rolls the transaction back (A6, E-7). Without the savepoint the
;;                      next statement would get 25P02 (QM-40′).
;;   sql-class-table, pg-error-class   compiler/sql-classes.rktd, read and validated; the class of a
;;                      PG error (SQLSTATE, constraint name), or #f.
;; Transaction semantics (G2-39′; semantics q-interp.rkt, "Transaction semantics"):
;;   dialect-isolation  the dialect record's isolation: pg "read committed" (RATIFY Q1, S0-pg's
;;                      default_transaction_isolation), sqlite "serializable".
;;   render-pg-keys     also the dtable defaults: an identity column becomes GENERATED BY DEFAULT AS
;;                      IDENTITY, a db-clock default statement_timestamp() (never now(), the
;;                      transaction start: QM-49), a literal default CAST('s' AS <type>).
;;   render-pg-setval   after a load with explicit ids: setval(<seq>, max(id) + 1, false) per identity.
;;   render-pg-dml      an insert that draws the identity is single-row: its `pre` statement draws
;;                      nextval in a statement of its own and the insert writes currval. PG folds a
;;                      literal's conversion at plan time, before an in-statement DEFAULT draws, so
;;                      a DEFAULT would draw on a CHECK or key error but not on a conversion error
;;                      (probed, G2-39′ RECORD); the separate draw realizes q-interp's rule, a draw on
;;                      every attempt (PGI-1 renders DEFAULT instead). With #:result? the statement
;;                      returns one row (affected, last-id, statement_timestamp()): an update counts
;;                      the rows whose old and new values differ (RETURNING old/new, text under
;;                      COLLATE "C"), q-interp's changed rows (A7). update-dirty writes its touch
;;                      columns only where an assigned value, cast to the column's full type (the
;;                      stored value wherever the assignment itself succeeds), differs from the old.
;;                      (db-clock) is statement_timestamp().
(require racket/match
         racket/string
         racket/list
         racket/runtime-path
         "q-schema.rkt"
         (only-in "q-interp.rkt" op-sym assert-concrete-ast! col-index-and-spec join-output-cols row-expand group-cols
                  resolve-join-col resolve-single-col parse-project-item
                  dcol-name dcol-type dtable-name dtable-cols dtable-primary dtable-uniques dtable-fks
                  dtable-defaults)
         (only-in "q-core.rkt" normalize-params infer-q-schema)
         (only-in "q-import.rkt" imp-table-name imp-table-cols imp-table-primary imp-table-unique
                  imp-col-name imp-col-type imp-col-nullable? imp-col-charset imp-col-collation)
         (only-in "coll-pg.rkt" pg-key-call pg-key-functions-sql)
         (prefix-in store: "store-schema.rkt"))

(provide render-sql-ddl
         render-sql-query
         schema-collated?
         render-pg-typed-ddl
         pg-typed-columns
         render-pg-keys
         render-pg-dml
         render-pg-tx
         render-pg-setval
         pg-isolation
         sql-class-table
         pg-error-class
         stmt-class-sqlstates pg-lock-key render-lock-ddl render-pg-op pg-lock-release-all
         keyset-pred)

(define q-hi (sub1 (expt 2 63)))
(define q-lo (- (expt 2 63)))

;; ---------------------------------------------------------------------------
;; The dialect record: pg and sqlite only.
;; ---------------------------------------------------------------------------
(struct dialect (name types bool-true bool-false param-prefix sum-cast bool-check? store-ddl? isolation))

(define dialects
  (list (dialect 'pg '((int . "BIGINT") (bool . "BOOLEAN") (text . "TEXT")) "TRUE" "FALSE" "$" "BIGINT" #f #t
                 "read committed")
        (dialect 'sqlite '((int . "INTEGER") (bool . "INTEGER") (text . "TEXT")) "1" "0" "?" "INTEGER" #t #f
                 "serializable")))

(define (dialect-of name)
  (or (findf (lambda (d) (eq? (dialect-name d) name)) dialects)
      (error 'q-render "unsupported SQL dialect: ~s" name)))

;; the PG transaction isolation (RATIFY Q1); checks/lib-s0-pg.sh sets and asserts the same
(define pg-isolation (dialect-isolation (dialect-of 'pg)))

(define (sql-type-name type name)
  (cdr (assq (if (text-type? type) 'text type) (dialect-types (dialect-of name)))))

;; ---------------------------------------------------------------------------
;; G2-22b′ collation keys
;; ---------------------------------------------------------------------------
(define (coll-of c) (and c (type-collation (q-col-type c)))) ; c is #f for a dtable column (render-pg-dml)
;; a collated, non-opaque_store column has the stored key column <col>__k
(define (key-col? c) (and (coll-of c) (not (memq 'opaque_store (q-col-domains c))) #t))
(define (key-col-name cname) (format "~a__k" cname))
(define (schema-collations schema)
  (remove-duplicates (for*/list ([t (q-schema-tables schema)] [c (q-table-cols t)] #:when (coll-of c)) (coll-of c))))
(define (schema-collated? schema) (pair? (schema-collations schema)))
;; The one way a query reads a key: the stored key column when there is one, else coll-pg's function
;; (QM-05 renders citext here instead).
(define (render-key coll sql [stored #f]) (or stored (pg-key-call coll sql)))
(define (no-sqlite-collation! name what)
  (when (eq? name 'sqlite) (error 'q-render "SQLite collation is unsupported (G2-22b′): ~a" what)))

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
  (define colls (schema-collations schema))
  (unless (null? colls) (no-sqlite-collation! name (format "collations ~a" colls)))
  (define table-ddls
    (for/list ([tbl (q-schema-tables schema)])
      (define tname (q-table-name tbl))
      (unless (valid-ident? tname) (error 'q-render "invalid table name: ~s" tname))
      (define col-defs
        (append*
         (for/list ([c (q-table-cols tbl)])
           (define cname (q-col-name c))
           (unless (valid-ident? cname) (error 'q-render "invalid column name: ~s" cname))
           (define key? (key-col? c))
           (cons
            (string-append
             "  " cname " " (col-type-sql tname c name)
             (if (q-col-not-null? c) " NOT NULL" "")
             (if (and (q-col-pk? c) (not key?)) " PRIMARY KEY" "")
             (if (and (dialect-bool-check? d) (eq? (q-col-type c) 'bool))
                 (format " CHECK (~a IN (0, 1))" cname)
                 "")
             (render-col-check cname (q-col-check c)))
            (if key?
                (list (format "  ~a TEXT COLLATE \"C\" GENERATED ALWAYS AS (~a) STORED~a~a"
                              (key-col-name cname) (pg-key-call (coll-of c) cname)
                              (if (q-col-not-null? c) " NOT NULL" "")
                              (if (q-col-pk? c) " PRIMARY KEY" "")))
                '())))))
      (define key-indexes
        (for/list ([c (q-table-cols tbl)] #:when (and (key-col? c) (not (q-col-pk? c))))
          (format "CREATE INDEX IF NOT EXISTS ~a__~a ON ~a (~a);\n"
                  tname (key-col-name (q-col-name c)) tname (key-col-name (q-col-name c)))))
      (string-append
       (format "CREATE TABLE IF NOT EXISTS ~a (\n~a\n);\n"
               tname
               (string-join col-defs ",\n"))
       (apply string-append key-indexes))))
  (string-append
   (pg-key-functions-sql colls)
   (enum-ddl schema name)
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

;; A resolved column reference: its SQL, its q-col, and the SQL of its stored key column (<col>__k of a
;; base-table scan), or #f.
(struct cref (sql col key))

(define (column-ref? e)
  (or (string? e) (and (pair? e) (eq? (op-sym (car e)) 'col))))

;; G2-22b′: the collation a comparison runs at: an explicit (collate e c) operand, else a collated
;; column operand, else none (q-rules coll-explicit has rejected any other mix). As q-interp's
;; compare-type.
(define (compare-coll es resolve-sql-col)
  (or (for/or ([e es])
        (match e [(list (app op-sym 'collate) _ (? string? c)) (string->symbol c)] [_ #f]))
      (for/or ([e es])
        (and (column-ref? e) (coll-of (cref-col (resolve-sql-col e)))))))

(define (render-sql-expr expr param-idx-map dialect resolve-sql-col)
  (define (ev e) (render-sql-expr e param-idx-map dialect resolve-sql-col))
  ;; e as coll's key: a base column of that collation reads its stored c__k
  (define (key-operand coll e)
    (match e
      [(list (app op-sym 'collate) inner _) (key-operand coll inner)]
      ['null "NULL"]
      [(? column-ref?)
       (define r (resolve-sql-col e))
       (render-key coll (cref-sql r) (and (eq? (coll-of (cref-col r)) coll) (cref-key r)))]
      [_ (render-key coll (ev e))]))
  (define (operands es)
    (define coll (compare-coll es resolve-sql-col))
    (cond [coll (no-sqlite-collation! dialect (format "a comparison under ~a" coll))
                (for/list ([e es]) (key-operand coll e))]
          [else (map ev es)]))
  (match expr
    [(? boolean? b) (render-sql-lit b dialect)]
    [(? exact-integer? n) (render-sql-lit n dialect)]
    [(list (app op-sym 'param) name _type)
     (define n (if (symbol? name) (symbol->string name) name))
     (render-param-token (hash-ref param-idx-map n) dialect)]
    ['null "NULL"]
    [(list (app op-sym 'collate) _ _)
     (error 'q-render "collate outside a comparison: ~s" expr)]
    [(list (app op-sym (and o (or 'is-null 'not-null))) a)
     (format "(~a IS ~aNULL)" (render-sql-expr a param-idx-map dialect resolve-sql-col) (if (eq? o 'is-null) "" "NOT "))]
    [(list (app op-sym 'in) a (? list? ms))
     (define ops (operands (cons a ms)))
     (format "(~a IN (~a))" (car ops) (string-join (cdr ops) ", "))]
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
     (define ops (operands (list a b)))
     (format "(~a ~a ~a)" (car ops) sql-op (cadr ops))]
    ;; G2-26′: contains as strpos over the two keys at the comparison's collation (a base column reads
    ;; its c__k). Exact under LR-09: p has no space or LIKE metacharacter, and the key spells one
    ;; character per weight (coll-pg: U+10000 + w), so no match straddles a weight boundary (QM-16b).
    ;; NULL on either side gives NULL (U).
    [(list (app op-sym 'contains) a b)
     (unless (compare-coll (list a b) resolve-sql-col) (error 'q-render "contains without a collation: ~s" expr))
     (define ops (operands (list a b)))
     (format "(strpos(~a, ~a) > 0)" (car ops) (cadr ops))]
    ;; G2-24′: SQL's row comparison (q-interp row-expand); each pair keyed as its own comparison
    [(list (app op-sym (and o (or 'row< 'row>))) (? pair? as) (? pair? bs))
     (define ps (for/list ([a as] [b bs]) (operands (list a b))))
     (format "((~a) ~a (~a))" (string-join (map car ps) ", ") (if (eq? o 'row<) "<" ">") (string-join (map cadr ps) ", "))]
    [ref (cref-sql (resolve-sql-col ref))]))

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

  ;; G2-22b′: a source that is a scan of a declared table (not a fixpoint/CTE binding) has its
  ;; columns' stored keys; (base-key base? alias c) is the SQL of c's <col>__k there, or #f.
  (define (base-scan? node cur-schema)
    (match node
      [(list (app op-sym 'scan) tbl) (and (schema-table-db cur-schema tbl) #t)]
      [_ #f]))
  (define (base-key base? alias c)
    (and base? (key-col? c)
         (if alias (format "~a.~a" alias (key-col-name (q-col-name c))) (key-col-name (q-col-name c)))))

  ;; DISTINCT ON / GROUP BY key expressions: a collated column's key, any other column itself
  (define (dedupe-key ref c) (if (coll-of c) (render-key (coll-of c) ref) ref))
  ;; the value a deduped column shows: q-interp's class-rep, the code point minimum over the key class
  ;; (UTF-8 byte order under "C" is code point order), for a collated column; any other column itself
  (define (dedupe-show ref c name) (if (coll-of c) (format "MIN(~a COLLATE \"C\") AS ~a" ref name) ref))
  (define (dedupe-on! cols what)
    (and (ormap coll-of cols) (begin (no-sqlite-collation! dialect what) #t)))

  (define (render-source node cur-schema)
    (match node
      [(list (app op-sym 'scan) tbl)
       (values tbl (q-table-cols (schema-table cur-schema tbl)))]
      [(list (app op-sym 'fixpoint) name base step)
       (define-values (sql cols) (render-node node cur-schema))
       ;; fixpoint hoists itself into CTE `name`, so it can be scanned directly by table name;
       ;; G2-22b′: with a collated column, its result is the CTE deduped by key (sql)
       (if (ormap coll-of cols)
           (values (format "(~a)" sql) cols)
           (values name cols))]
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
    (define lbase? (base-scan? lhs cur-schema))
    (define rbase? (base-scan? rhs cur-schema))
    (define nleft (length lcols))
    (define key-map
      (for/hash ([oc out-cols] [i (in-naturals)])
        (values (q-col-name oc)
                (if (< i nleft)
                    (base-key lbase? lalias (list-ref lcols i))
                    (base-key rbase? ralias (list-ref rcols (- i nleft)))))))
    (define on-sql
      (render-sql-expr on-pred param-idx-map dialect
                       (lambda (ref)
                         (define-values (side _idx c) (resolve-join-col ref lcols rcols))
                         (define alias (if (eq? side 'left) lalias ralias))
                         (cref (format "~a.~a" alias (q-col-name c)) c
                               (base-key (if (eq? side 'left) lbase? rbase?) alias c)))))
    (define where-sql
      (if maybe-filter
          (format " WHERE ~a"
                  (render-sql-expr maybe-filter param-idx-map dialect
                                   (lambda (ref)
                                     (define-values (_ c) (resolve-single-col ref out-cols))
                                     (cref (hash-ref col-map (q-col-name c)) c (hash-ref key-map (q-col-name c))))))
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
       (define base? (base-scan? (list 'scan tbl) cur-schema))
       (define pred-sql
         (render-sql-expr pred param-idx-map dialect
                          (lambda (ref)
                            (define-values (_ c) (resolve-single-col ref cols))
                            (cref (q-col-name c) c (base-key base? #f c)))))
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
                            (cref (format "~a.~a" alias (q-col-name c)) c #f))))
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
       (define base? (base-scan? (list 'scan tbl) cur-schema))
       (define pred-sql
         (render-sql-expr pred param-idx-map dialect
                          (lambda (ref)
                            (define-values (_ c) (resolve-single-col ref cols))
                            (cref (q-col-name c) c (base-key base? #f c)))))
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
       (define refs (for/list ([c cols]) (format "~a.~a" alias (q-col-name c))))
       ;; G2-22b′: over a collated column, GROUP BY the keys and show class-rep
       (values (if (dedupe-on! cols "DISTINCT over a collated column")
                   (format "SELECT ~a FROM (~a) AS ~a GROUP BY ~a"
                           (string-join (for/list ([r refs] [c cols]) (dedupe-show r c (q-col-name c))) ", ")
                           sub-sql
                           alias
                           (string-join (map dedupe-key refs cols) ", "))
                   (format "SELECT DISTINCT ~a FROM (~a) AS ~a"
                           (string-join refs ", ")
                           sub-sql
                           alias))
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
       (void (dedupe-on! key-specs "GROUP BY a collated column"))
       ;; G2-22b′: a collated key groups by its key and shows class-rep
       (define key-sels (for/list ([r key-refs] [c key-specs] [k key-cols]) (dedupe-show r c k)))
       (values (format "SELECT ~a, CAST(SUM(~a.~a) AS ~a) AS ~a FROM (~a) AS ~a GROUP BY ~a"
                       (string-join key-sels ", ")
                       g-alias sum-col sum-cast alias-name
                       sub-sql g-alias
                       (string-join (map dedupe-key key-refs key-specs) ", "))
               (append key-specs (list (q-col alias-name 'int #t sum-tags #f #f '()))))]
      ;; G2-25′: (group KEYS DEPS AGGS rel). Keys as group-sum's (a collated key by its key, showing
      ;; class-rep); DEPS shown raw and added to the GROUP BY (q-rules fd-group: the keys determine them,
      ;; so no group splits; PG infers no dependency through a subquery); no GROUP BY with no keys and no
      ;; DEPS, so the aggregate gives one row over no rows. SUM is cast as group-sum's.
      [(list (app op-sym 'group) keys deps aggs rel)
       (define-values (sub-sql cols) (render-node rel cur-schema))
       (define g (fresh-alias "g"))
       (define out (group-cols keys deps aggs cols))
       (define key-specs (take out (length keys)))
       (define (ref n) (format "~a.~a" g n))
       (void (dedupe-on! key-specs "GROUP BY a collated column"))
       (define sels
         (append (for/list ([c key-specs]) (dedupe-show (ref (q-col-name c)) c (q-col-name c)))
                 (for/list ([d deps]) (ref d))
                 (for/list ([a aggs])
                   (match-define (list name (list (app op-sym fn) c ...)) a)
                   (format "~a AS ~a"
                           (case fn
                             [(count) "COUNT(*)"]
                             [(count-col) (format "COUNT(~a)" (ref (car c)))]
                             [(sum) (format "CAST(SUM(~a) AS ~a)" (ref (car c)) (dialect-sum-cast (dialect-of dialect)))]
                             [(min) (format "MIN(~a)" (ref (car c)))]
                             [(max) (format "MAX(~a)" (ref (car c)))])
                           name))))
       (define by (append (for/list ([c key-specs]) (dedupe-key (ref (q-col-name c)) c)) (map ref deps)))
       (values (format "SELECT ~a FROM (~a) AS ~a~a" (string-join sels ", ") sub-sql g
                       (if (null? by) "" (format " GROUP BY ~a" (string-join by ", "))))
               out)]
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
       ;; G2-22b′: the recursive UNION dedupes raw values (PG cannot dedupe a CTE by key). Every step
       ;; comparison is by key, and q-rules coll-fixpoint-step rejects a step comparing a collated column
       ;; under any collation but its own (a collate on any operand), so the key classes reached are
       ;; q-interp's, and so is each class's per-column code point minimum; one row per class shows it.
       (values (if (dedupe-on! bcols "a fixpoint over a collated column")
                   (format "SELECT ~a FROM ~a GROUP BY ~a"
                           (string-join (for/list ([n col-names] [c bcols]) (dedupe-show n c n)) ", ")
                           name
                           (string-join (map dedupe-key col-names bcols) ", "))
                   (format "SELECT ~a FROM ~a" (string-join col-names ", ") name))
               bcols)]))

  ;; G2-24′: order-by, limit and keyset at the top (q-interp order-top): the inner relation as a
  ;; subquery, ORDER BY in the scan order with explicit NULLS FIRST/LAST, the keyset's successor
  ;; predicate (keyset-pred), LIMIT n (+ probe).
  (define (render-top q)
    (define-values (keys rel n probe cur)
      (match q
        [(list (app op-sym 'order-by) keys rel) (values keys rel #f 0 #f)]
        [(list (app op-sym 'limit) n (list _ keys rel)) (values keys rel n 0 #f)]
        [(list (app op-sym 'keyset) keys cur n probe rel) (values keys rel n probe cur)]
        [_ (values #f q #f 0 #f)]))
    (define-values (sub cols) (render-node rel schema))
    (cond
      [(not keys) (values sub cols)]
      [else
       (define (resolve ref) (let-values ([(_i c) (resolve-single-col ref cols)]) (cref (format "_o.~a" (q-col-name c)) c #f)))
       (define back? (and cur (eq? (op-sym (car cur)) 'before)))
       (define lead-null? (not (q-col-not-null? (cref-col (resolve (caar keys))))))
       (define where (if cur (format " WHERE ~a" (render-sql-expr (keyset-pred keys (op-sym (car cur)) (cdr cur) lead-null?)
                                                                   param-idx-map dialect resolve)) ""))
       (define order
         (for/list ([k keys])
           (define c (cref-col (resolve (car k))))
           (define-values (desc? nf?) (key-scan k back?))
           (format "~a ~a NULLS ~a" (order-expr c (cref-sql (resolve (car k))) dialect) (if desc? "DESC" "ASC") (if nf? "FIRST" "LAST"))))
       (define lim (if n (format " LIMIT ~a~a" (render-sql-expr n param-idx-map dialect resolve) (if (= probe 1) " + 1" "")) ""))
       (values (format "SELECT ~a FROM (~a) AS _o~a ORDER BY ~a~a"
                       (string-join (for/list ([c cols]) (format "_o.~a" (q-col-name c))) ", ") sub where (string-join order ", ") lim)
               cols)]))
  (define-values (main-sql _out-cols) (render-top q))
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

;; G2-23′: the bad-string and bad-date CHECKs (suffixes as in compiler/sql-classes.rktd).
(define (strict-checks c q)
  (define cname (imp-col-name c))
  (match (imp-col-type c)
    [(list 'text (or "varchar" "tinytext" "text" "mediumtext" "longtext") _)
     #:when (equal? (imp-col-charset c) "utf8mb3")
     (format " CONSTRAINT ~a CHECK (~a !~~ '[\\U00010000-\\U0010FFFF]')"
             (pg-ident! (format "~a__bmp" cname) "bmp constraint name") q)]
    [(list 'timestamp _)
     (format " CONSTRAINT ~a CHECK (~a BETWEEN '1970-01-01 00:00:01+00' AND '2038-01-19 03:14:07.999999+00')"
             (pg-ident! (format "~a__date" cname) "date constraint name") q)]
    [_ ""]))

;; G2-22b′: the text columns of a table's primary and unique keys get the generated key column
;; <col>__k under their (q-import-resolved) collation, and the key is rendered over it. Free text that
;; is in no key gets none: a generated key would make a value outside the collation's domain
;; unstorable (an emoji under utf8mb4_bin, whose table is BMP; non-ASCII under unicode_ci).
(define (typed-text? c) (eq? (car (imp-col-type c)) 'text))
(define (typed-key-cols tb)
  (define in-key (remove-duplicates (append (imp-table-primary tb) (append-map cdr (imp-table-unique tb)))))
  (for/list ([c (imp-table-cols tb)] #:when (and (typed-text? c) (member (imp-col-name c) in-key))) c))
(define (typed-key-ref tb cname)
  (if (for/or ([c (typed-key-cols tb)]) (equal? (imp-col-name c) cname)) (key-col-name cname) cname))

;; tables: q-import imp-tables; raw-type: (table-name column-name) -> the source MySQL type string.
(define (render-pg-typed-ddl tables raw-type)
  (define key-names
    (append* (for/list ([tb tables])
               (cons (format "~a_pkey" (imp-table-name tb)) (map car (imp-table-unique tb))))))
  (unless (= (length key-names) (length (remove-duplicates key-names)))
    (error 'q-render "two keys share a constraint name: ~s" key-names))
  (define fns
    (pg-key-functions-sql (for*/list ([tb tables] [c (typed-key-cols tb)]) (imp-col-collation c))))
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
                           (pg-ident! (range-name cname) "range constraint name") q (car range))])
           (strict-checks c q))))
      (define kdefs
        (for/list ([c (typed-key-cols tb)])
          (define cname (imp-col-name c))
          (format "  ~a text COLLATE \"C\" GENERATED ALWAYS AS (~a) STORED~a"
                  (pg-ident! (key-col-name cname) "key column name")
                  (pg-key-call (imp-col-collation c) (pg-ident! cname "column name"))
                  (if (imp-col-nullable? c) "" " NOT NULL"))))
      (define (key-list cols)
        (string-join (for/list ([cn cols]) (pg-ident! (typed-key-ref tb cn) "key column name")) ", "))
      (define cdefs
        (append
         (if (pair? (imp-table-primary tb))
             (list (format "  CONSTRAINT ~a PRIMARY KEY (~a)" (pg-ident! (format "~a_pkey" tname) "key name")
                           (key-list (imp-table-primary tb))))
             '())
         (for/list ([u (imp-table-unique tb)])
           (format "  CONSTRAINT ~a UNIQUE (~a)" (pg-ident! (car u) "key name") (key-list (cdr u))))))
      (format "CREATE TABLE ~a (\n~a\n);\n" (pg-ident! tname "table name") (string-join (append defs kdefs cdefs) ",\n"))))
  (string-append fns (apply string-append types) (apply string-append tbls)))

;; The rendered map: one row per column, (table column data_type udt_name char_len num_prec num_scale
;; dt_prec is_nullable), every cell a string, SQL NULL as "-".
(define (pg-typed-columns tables raw-type)
  (append
   (for*/list ([tb tables] [c (imp-table-cols tb)])
     (define tname (imp-table-name tb))
     (define-values (_ty facts _range) (pg-column tname c (raw-type tname (imp-col-name c))))
     (append (list tname (imp-col-name c))
             (for/list ([f facts]) (if f (~a f) "-"))
             (list (if (imp-col-nullable? c) "YES" "NO"))))
   ;; G2-22b′ generated key columns
   (for*/list ([tb tables] [c (typed-key-cols tb)])
     (list (imp-table-name tb) (key-col-name (imp-col-name c)) "text" "text" "-" "-" "-" "-"
           (if (imp-col-nullable? c) "YES" "NO")))))

;; ---------------------------------------------------------------------------
;; Strict DML on PostgreSQL (G2-23′)
;; ---------------------------------------------------------------------------
(define-runtime-path sql-classes-path "sql-classes.rktd")

;; ((class kind (mysql ...) ((sqlstate suffix) ...)) ...), validated: classes unique, kinds stmt/env,
;; SQLSTATEs five characters, and no (SQLSTATE, suffix) pair under two classes.
(define sql-class-table
  (let ([t (call-with-input-file sql-classes-path read)])
    (unless (and (list? t)
                 (andmap (lambda (r)
                           (match r
                             [(list (? symbol?) (or 'stmt 'env) (list (? exact-integer?) ...)
                                    (list (list (? string? st) (or #f (? string?))) ..1))
                              (andmap (lambda (x) (= (string-length x) 5)) st)]
                             [_ #f]))
                         t)
                 (= (length t) (length (remove-duplicates (map car t))))
                 (let ([ps (append-map cadddr t)]) (= (length ps) (length (remove-duplicates ps)))))
      (error 'q-render "malformed compiler/sql-classes.rktd"))
    t))

(define stmt-class-sqlstates
  (remove-duplicates (for*/list ([r sql-class-table] #:when (eq? (cadr r) 'stmt) [p (cadddr r)]) (car p))))

;; the class of a PG error, or #f when none or more than one entry matches
(define (pg-error-class sqlstate conname)
  (define hits
    (remove-duplicates
     (for*/list ([r sql-class-table] [p (cadddr r)]
                 #:when (and (equal? (car p) sqlstate)
                             (or (not (cadr p)) (and (string? conname) (string-suffix? conname (cadr p))))))
       (car r))))
  (and (= (length hits) 1) (car hits)))

;; the PostgreSQL type a literal is cast to: the column's type with no length, precision or scale
(define (pg-cast-type t)
  (match t
    [(list 'int bits u?) (let ([ty (cadr (assoc (list bits u?) pg-int-types))])
                           (if (string-prefix? ty "numeric") "numeric" ty))]
    [(list 'decimal _ _ _) "numeric"]
    [(list 'text "varchar" _) "varchar"]
    [(list 'text (or "tinytext" "text" "mediumtext" "longtext") _) "text"]
    [(list 'date) "date"]
    [(list 'datetime _) "timestamp"]
    [(list 'timestamp _) "timestamptz"]
    [_ (error 'q-render "no strict DML rendering for a ~s column" t)]))

(define (dtable-in schema t)
  (or (findf (lambda (tb) (equal? (dtable-name tb) t)) schema)
      (error 'q-render "unknown table ~s" t)))
(define (dcol-in tb c)
  (or (findf (lambda (x) (equal? (dcol-name x) c)) (dtable-cols tb))
      (error 'q-render "~a: unknown column ~s" (dtable-name tb) c)))
(define (no-text-key! tb cols)
  (for ([c cols] #:when (eq? (car (dcol-type (dcol-in tb c))) 'text))
    (error 'q-render "~a: key column ~a is text (a dtable has no collation; a text key is keyed on <col>__k, typed DDL only: G2-22b′)" (dtable-name tb) c)))
(define (ident-list cs) (string-join (for/list ([c cs]) (pg-ident! c "column name")) ", "))

(define (identity-of tb) (for/first ([d (dtable-defaults tb)] #:when (eq? (cdr d) 'identity)) (car d)))
(define (serial-seq tb)
  (format "pg_get_serial_sequence('~a', '~a')" (pg-ident! (dtable-name tb) "table name") (identity-of tb)))

(define (render-pg-keys schema)
  (string-append*
   (for/list ([tb schema])
     (define t (pg-ident! (dtable-name tb) "table name"))
     (string-append
      (if (null? (dtable-primary tb))
          ""
          (begin (no-text-key! tb (dtable-primary tb))
                 (format "ALTER TABLE ~a ADD CONSTRAINT ~a PRIMARY KEY (~a);\n" t
                         (pg-ident! (format "~a_pkey" (dtable-name tb)) "key name") (ident-list (dtable-primary tb)))))
      (string-append*
       (for/list ([u (dtable-uniques tb)])
         (no-text-key! tb (cdr u))
         (format "ALTER TABLE ~a ADD CONSTRAINT ~a UNIQUE (~a);\n" t (pg-ident! (car u) "key name") (ident-list (cdr u)))))
      (string-append*
       (for/list ([fk (dtable-fks tb)])
         (match-define (list name cols rt rcols) fk)
         (no-text-key! tb cols)
         (format "ALTER TABLE ~a ADD CONSTRAINT ~a FOREIGN KEY (~a) REFERENCES ~a (~a);\n" t
                 (pg-ident! name "key name") (ident-list cols) (pg-ident! rt "table name") (ident-list rcols))))
      ;; G2-39′: identity and column defaults
      (string-append*
       (for/list ([d (dtable-defaults tb)])
         (define c (pg-ident! (car d) "column name"))
         (define ty (dcol-type (dcol-in tb (car d))))
         (match (cdr d)
           ['identity
            (unless (and (member (car d) (dtable-primary tb)) (eq? (car ty) 'int))
              (error 'q-render "~a: identity column ~a is not an int primary-key column" (dtable-name tb) (car d)))
            (format "ALTER TABLE ~a ALTER COLUMN ~a ADD GENERATED BY DEFAULT AS IDENTITY;\n" t c)]
           ['db-clock
            (unless (member ty '((datetime 6) (timestamp 6)))
              (error 'q-render "~a.~a: a db-clock default needs datetime(6) or timestamp(6)" (dtable-name tb) (car d)))
            (format "ALTER TABLE ~a ALTER COLUMN ~a SET DEFAULT statement_timestamp();\n" t c)]
           [(list (app op-sym 'lit) (? string? v))
            (format "ALTER TABLE ~a ALTER COLUMN ~a SET DEFAULT CAST(~a AS ~a);\n" t c (sql-string v) (pg-cast-type ty))]
           [x (error 'q-render "~a.~a: unknown default ~s" (dtable-name tb) (car d) x)])))))))

;; G2-39′: after a load with explicit ids, each identity sequence continues after the greatest id
(define (render-pg-setval schema)
  (for/list ([tb schema] #:when (identity-of tb))
    (format "SELECT setval(~a, coalesce(max(~a), 0) + 1, false) FROM ~a" (serial-seq tb)
            (pg-ident! (identity-of tb) "column name") (pg-ident! (dtable-name tb) "table name"))))

;; the column's PostgreSQL type with its length, precision and scale (update-dirty's comparison)
(define (pg-full-type t)
  (match t
    [(list 'int bits u?) (cadr (assoc (list bits u?) pg-int-types))]
    [(list 'decimal p s _) (format "numeric(~a,~a)" p s)]
    [(list 'text "varchar" n) (format "varchar(~a)" n)]
    [(list 'datetime fsp) (format "timestamp(~a)" fsp)]
    [(list 'timestamp fsp) (format "timestamptz(~a)" fsp)]
    [_ (pg-cast-type t)]))

;; stmt -> (values sql params pre); params are strings or 'null, bound untyped (the cast types
;; them); pre is #f or the identity draw to run first. #:result? wraps the statement so that it
;; returns (affected, last-id, statement_timestamp()) as text.
(define (render-pg-dml schema stmt #:result? [result? #f])
  (define params '())
  (define (param! v)
    (when (and (string? v) (regexp-match? #rx"[\t\n\r]" v))
      (error 'q-render "a literal with a tab or newline: ~s" v))
    (set! params (append params (list v)))
    (format "$~a" (length params)))
  (define (lit tb c v)
    (if (or (string? v) (eq? v 'null))
        (format "CAST(~a AS ~a)" (param! v) (pg-cast-type (dcol-type (dcol-in tb c))))
        (error 'q-render "~a.~a: a literal must be a string or null, got ~s" (dtable-name tb) c v)))
  (define (expr tb c e)
    (match e
      ['null "NULL"]
      [(? exact-integer? n) (render-sql-lit n 'pg)]
      [(list (app op-sym 'lit) (? string? v)) (lit tb c v)]
      [(list (app op-sym 'db-clock)) "statement_timestamp()"]
      ;; exact, as q-interp's dml-eval: PG computes int2/int4/int8 add/sub in the operand type and
      ;; raises 22003 when that overflows, so every operand is cast to numeric; only the assignment
      ;; to the column applies a range (its type, 22003, or its __range CHECK). PGA-1 drops the cast.
      [(list (app op-sym (and o (or 'add 'sub))) a b)
       (format "(CAST(~a AS numeric) ~a CAST(~a AS numeric))"
               (expr tb c a) (if (eq? o 'add) "+" "-") (expr tb c b))]
      [(? string? r) (begin (dcol-in tb r) (pg-ident! r "column name"))]
      [_ (error 'q-render "no PostgreSQL rendering for DML expression ~s" e)]))
  (define (c-coll tb c) (if (eq? (car (dcol-type (dcol-in tb c))) 'text) " COLLATE \"C\"" ""))
  (define (where-sql tb pred)
    (render-sql-expr pred (hash) 'pg
                     (lambda (ref)
                       (define c (match ref [(? string? s) s] [(list (app op-sym 'col) (? string? s)) s]))
                       (dcol-in tb c)
                       ;; a dtable column carries no collation (no <col>__k): compared raw
                       (cref (pg-ident! c "column name") #f #f))))
  (define pre #f)
  (define-values (sql wrap)
    (match stmt
      [(list (app op-sym 'insert) t (? list? cs) (? list? vss))
       (define tb (dtable-in schema t))
       (define idc (identity-of tb))
       (define draw? (and idc (not (member idc cs))))
       ;; the draw runs in a statement of its own, before this one is planned (PGI-1: DEFAULT instead)
       (define pre-draw? draw?)
       (when (and pre-draw? (not (= (length vss) 1)))
         (error 'q-render "~a: a multi-row insert that draws the identity is not rendered" t))
       (when pre-draw? (set! pre (format "SELECT nextval(~a)" (serial-seq tb))))
       (values
        (format "INSERT INTO ~a (~a) VALUES ~a" (pg-ident! t "table name") (ident-list (if pre-draw? (cons idc cs) cs))
                (string-join (for/list ([vs vss])
                               (format "(~a)" (string-join (append (if pre-draw? (list (format "currval(~a)" (serial-seq tb))) '())
                                                                   (for/list ([c cs] [v vs]) (lit tb c v)))
                                                           ", ")))
                             ", "))
        (lambda (q) (format "WITH w AS (~a RETURNING ~a) SELECT count(*)::text, ~a, statement_timestamp()::text FROM w"
                            q (if draw? (pg-ident! idc "column name") "1")
                            (if draw? (format "min(~a)::text" (pg-ident! idc "column name")) "NULL"))))]
      [(list* (app op-sym (and kind (or 'update 'update-dirty))) t (list (app op-sym 'where) pred)
              (list* (app op-sym 'assign) as) more)
       (define tb (dtable-in schema t))
       (define ts (match more ['() '()] [(list (list* (app op-sym 'touch) ts)) ts]))
       ;; rendered (and its parameters bound) only when a touch needs it
       (define dirty
         (and (eq? kind 'update-dirty) (pair? ts)
              (string-join (for/list ([a as])
                        (match-define (list c e) a)
                        (format "CAST(~a AS ~a)~a IS DISTINCT FROM ~a~a" (expr tb c e) (pg-full-type (dcol-type (dcol-in tb c)))
                                (c-coll tb c) (pg-ident! c "column name") (c-coll tb c)))
                      " OR ")))
       (values
        (format "UPDATE ~a SET ~a WHERE ~a" (pg-ident! t "table name")
                (string-join (append
                              (for/list ([a as])
                                (match-define (list c e) a)
                                (format "~a = ~a" (pg-ident! c "column name") (expr tb c e)))
                              (for/list ([a ts])
                                (match-define (list c e) a)
                                (define q (pg-ident! c "column name"))
                                (if (eq? kind 'update-dirty)
                                    (format "~a = CASE WHEN ~a THEN ~a ELSE ~a END" q dirty (expr tb c e) q)
                                    (format "~a = ~a" q (expr tb c e)))))
                             ", ")
                (where-sql tb pred))
        (lambda (q)
          (format "WITH w AS (~a RETURNING ~a AS ch) SELECT (count(*) FILTER (WHERE ch))::text, NULL, statement_timestamp()::text FROM w"
                  q (string-join (for/list ([a (append as ts)])
                                   (define c (car a))
                                   (define q (pg-ident! c "column name"))
                                   (format "(old.~a~a IS DISTINCT FROM new.~a~a)" q (c-coll tb c) q (c-coll tb c)))
                                 " OR "))))]
      [_ (error 'q-render "unknown DML statement ~s" stmt)]))
  (values (if result? (wrap sql) sql) params pre))

;; prog: ((fail|continue STMT) ...) -> one line per statement for q_pg_runner --tx:
;;   STMT <i> <catch> <pre> <ok> <err> <sql> <nparams> <param>...   (TAB-separated; "-" = none,
;;   a NULL parameter is \N). The runner runs pre, then sql; on success ok; on an error whose
;;   SQLSTATE is in catch, err, and goes on; on any other error it rolls the transaction back.
;;   Statements are numbered from #:first; #:result? as render-pg-dml (the runner prints RESULT).
(define (render-pg-tx schema prog #:first [first 1] #:result? [result? #f])
  (for/list ([step prog] [i (in-naturals first)])
    (match-define (list (app op-sym mode) stmt) step)
    (define-values (sql params draw) (render-pg-dml schema stmt #:result? result?))
    (define-values (catch pre ok err)
      (case mode
        [(continue) (values (string-join stmt-class-sqlstates ",")
                            (string-append "SAVEPOINT q_sp" (if draw (string-append "; " draw) ""))
                            "RELEASE SAVEPOINT q_sp"
                            "ROLLBACK TO SAVEPOINT q_sp; RELEASE SAVEPOINT q_sp")]
        [(fail) (values "-" (or draw "-") "-" "-")]
        [else (error 'q-render "unknown statement mode ~s" mode)]))
    (string-join (append (list "STMT" (~a i) catch pre ok err sql (~a (length params)))
                         (for/list ([p params]) (if (eq? p 'null) "\\N" p)))
                 "\t")))

;; ---------------------------------------------------------------------------
;; Locks (G2-40′; G2-DAG-PG row G2-40′; semantics q-interp.rkt q-tx-locks). PostgreSQL only:
;; SQLite is declared unsupported (RATIFY OPEN 7), render-lock-ddl refuses it.
;;   pg-lock-key T P      the advisory key of template id T and parameter P (SQL text): the two-int4
;;                        form, never one int8 hash of a name (QM-39′).
;;   render-lock-ddl D    for 'pg the function q_lock(t, p, wait_ms) -> 0 | 1: lock_timeout set
;;                        LOCAL (set_config(.., true)) to the template's wait, a SESSION-level
;;                        pg_advisory_lock in a PL/pgSQL block (a subtransaction): on success the
;;                        block is released (the RELEASE path) and the result is 1; 55P03
;;                        (lock_not_available) rolls the block back (the ROLLBACK TO path) and the
;;                        result is 0, the transaction usable. The saved lock_timeout is restored
;;                        on both paths (a LOCAL setting outlives the block's release).
;;                        Session-level, not pg_advisory_xact_lock: on PostgreSQL 19 a ROLLBACK TO
;;                        of an op savepoint frees an xact lock taken inside it, against q-interp's
;;                        outermost lifetime (corpus case b); a session lock survives it, and
;;                        COMMIT and ROLLBACK alike, so pg-lock-release-all runs after the outermost
;;                        end on both paths (never before COMMIT: under READ COMMITTED an earlier
;;                        release lets the next holder miss this transaction's writes).
;;   render-pg-op S T P   P a q-tx-locks program over templates T: one q_pg_runner --tx line per step.
;;                        A DML step is render-pg-tx's STMT line; (lock name p) is
;;                        LOCK <i> SELECT q_lock($1, $2, $3) 3 <id> <p> <wait-ms>; (savepoint),
;;                        (release), (rollback-to) are TX <i> <sql> on the op savepoint q_op.
(define (pg-lock-key t p) (format "~a, ~a" t p))

(define (render-lock-ddl d)
  (unless (eq? d 'pg) (error 'q-render "lock: unsupported on ~a (RATIFY OPEN 7)" d))
  (string-append
   "CREATE FUNCTION q_lock(t int4, p int4, wait_ms int4) RETURNS int4 LANGUAGE plpgsql AS $q$\n"
   "DECLARE saved text := current_setting('lock_timeout');\n"
   "BEGIN\n"
   "  IF wait_ms < 1 THEN RAISE EXCEPTION 'q_lock: wait_ms must be >= 1'; END IF;\n"
   "  PERFORM set_config('lock_timeout', wait_ms || 'ms', true);\n"
   "  BEGIN\n"
   "    PERFORM pg_advisory_lock(" (pg-lock-key "t" "p") ");\n"
   "  EXCEPTION WHEN lock_not_available THEN\n"
   "    PERFORM set_config('lock_timeout', saved, true);\n"
   "    RETURN 0;\n"
   "  END;\n"
   "  PERFORM set_config('lock_timeout', saved, true);\n"
   "  RETURN 1;\n"
   "END $q$;\n"))

(define pg-lock-release-all "SELECT pg_advisory_unlock_all()")

(define (render-pg-op schema tpls prog)
  (for/list ([step prog] [i (in-naturals 1)])
    (match step
      [(list (app op-sym 'lock) name p)
       (match-define (list _ id lo hi w)
         (or (assoc name tpls) (error 'q-render "lock ~a: no template" name)))
       (unless (and (exact-integer? p) (<= lo p hi) (<= (- (expt 2 31)) lo hi (sub1 (expt 2 31)))
                    (<= (- (expt 2 31)) id (sub1 (expt 2 31))) (exact-positive-integer? w))
         (error 'q-render "lock ~a ~s: outside the declared int4 template" name p))
       (format "LOCK\t~a\tSELECT q_lock($1::int4, $2::int4, $3::int4)\t3\t~a\t~a\t~a" i id p w)]
      [(list (app op-sym 'savepoint)) (format "TX\t~a\tSAVEPOINT q_op" i)]
      [(list (app op-sym 'release)) (format "TX\t~a\tRELEASE SAVEPOINT q_op" i)]
      [(list (app op-sym 'rollback-to)) (format "TX\t~a\tROLLBACK TO SAVEPOINT q_op; RELEASE SAVEPOINT q_op" i)]
      [_ (regexp-replace #rx"^STMT\t1\t" (car (render-pg-tx schema (list step))) (format "STMT\t~a\t" i))])))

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
  ;; G2-23′: utf8mb3 text carries the bad-string CHECK, timestamp the MySQL TIMESTAMP range (bad-date)
  (check-equal? (col-def "issue" "notes") "text CONSTRAINT \"notes__bmp\" CHECK (\"notes\" !~ '[\\U00010000-\\U0010FFFF]')")
  (check-equal? (col-def "issue" "created") "timestamp(0)")
  (check-equal? (col-def "issue" "modified")
                "timestamptz(0) CONSTRAINT \"modified__date\" CHECK (\"modified\" BETWEEN '1970-01-01 00:00:01+00' AND '2038-01-19 03:14:07.999999+00')")
  (check-equal? (col-def "issue" "synced_at") "timestamp(6)")
  (check-equal? (col-def "webhook_events" "payload") "jsonb")
  (check-equal? (col-def "jobs" "status") "\"jobs__status__enum\" NOT NULL")
  (check-regexp-match #rx"CREATE TYPE \"jobs__status__enum\" AS ENUM \\('pending', 'processing', 'completed'\\);" ddl)
  ;; every type precedes every table
  (check-true (< (car (last (regexp-match-positions* #rx"CREATE TYPE" ddl)))
                 (car (car (regexp-match-positions* #rx"CREATE TABLE" ddl)))))
  ;; G2-22b′: the keys, over the generated key columns of their text columns, and their functions
  (check-equal? (col-def "issue" "name__k")
                "text COLLATE \"C\" GENERATED ALWAYS AS (fg_key_utf8mb3_general_ci(\"name\")) STORED")
  (check-regexp-match #rx"CONSTRAINT \"issue_project_name_unique\" UNIQUE \\(\"project_id\", \"name__k\"\\)" ddl)
  (check-regexp-match #rx"CONSTRAINT \"issue_uuid_unique\" UNIQUE \\(\"uuid__k\"\\)" ddl)
  (check-regexp-match #rx"CONSTRAINT \"issue_followers_pkey\" PRIMARY KEY \\(\"issue_id\", \"user_id\"\\)" ddl)
  (check-equal? (regexp-match* #rx"FUNCTION (fg_key_[a-z0-9_]+)" ddl #:match-select cadr)
                '("fg_key_utf8mb3_general_ci" "fg_key_utf8mb4_bin" "fg_key_utf8mb4_unicode_ci"))
  (check-regexp-match #rx"CONSTRAINT \"tokens_pkey\" PRIMARY KEY \\(\"id__k\"\\)" ddl)
  (check-false (regexp-match? (regexp (string-append "notes__k|cit" "ext")) ddl))
  (define m (pg-typed-columns tables raw-type))
  (check-equal? (length m) 50)
  (check-equal? (assoc "proj_seq_num" (map cdr (filter (lambda (r) (equal? (car r) "issue")) m)))
                '("proj_seq_num" "bigint" "int8" "-" "64" "0" "-" "YES"))
  ;; no identifier longer than 63 bytes is silently truncated
  (check-exn #rx"at most 63 bytes" (lambda () (pg-ident! (make-string 64 #\a) "x")))
  ;; add/sub is exact on PG, as in q-interp: every operand is cast to numeric (PGA-1 drops it)
  (let ()
    (local-require (only-in "q-interp.rkt" dcol dtable))
    (define ds (list (dtable "t" (list (dcol "id" '(int 32 #f) #f #f) (dcol "a" '(int 16 #f) #t #f)
                                       (dcol "b" '(int 64 #f) #t #f))
                             '("id") '() '() '())))
    (define-values (sql ps _pre)
      (render-pg-dml ds '(update "t" (where (= "id" 1)) (assign ("b" (sub (add "a" "a") 1))))))
    (check-equal? sql (string-append "UPDATE \"t\" SET \"b\" = (CAST((CAST(\"a\" AS numeric) + CAST(\"a\" AS numeric))"
                                     " AS numeric) - CAST(1 AS numeric)) WHERE (\"id\" = 1)"))
    (check-equal? ps '()))

  ;; G2-22b′ collation over the collation corpus schema (checks/qcoll/schema.json).
  (define-runtime-path qcoll-path "../checks/qcoll/schema.json")
  (define cs (load-q-schema qcoll-path))
  (define cddl (render-sql-ddl cs 'pg))
  (check-regexp-match #rx"  name__k TEXT COLLATE \"C\" GENERATED ALWAYS AS \\(fg_key_utf8mb3_general_ci\\(name\\)\\) STORED NOT NULL,\n" cddl)
  (check-regexp-match #rx"  handle__k TEXT COLLATE \"C\" GENERATED ALWAYS AS \\(fg_key_utf8mb3_general_ci\\(handle\\)\\) STORED NOT NULL PRIMARY KEY" cddl)
  (check-regexp-match #rx"  handle TEXT NOT NULL,\n" cddl)
  (check-regexp-match #rx"CREATE INDEX IF NOT EXISTS people__name__k ON people \\(name__k\\);" cddl)
  (check-false (regexp-match? (regexp (string-append "note__k|cit" "ext")) cddl))
  (check-false (regexp-match? #rx"word__k" cddl))
  (check-exn #rx"SQLite collation is unsupported" (lambda () (render-sql-ddl cs 'sqlite)))
  (define (cq q [ps '(("p" "text"))]) (render-sql-query q cs ps 'pg))
  ;; = on a base scan reads the stored key; the parameter is keyed by the same function
  (check-equal? (cq '(project ("id") (filter (= "name" (param "p" "text")) (scan "people"))))
                "SELECT id FROM people WHERE (name__k = fg_key_utf8mb3_general_ci($1))")
  ;; an explicit collate keys both sides under its collation (no stored key of another collation)
  (check-regexp-match #rx"fg_key_utf8mb3_bin\\(name\\) = code__k"
                      (cq '(filter (= (collate "name" "utf8mb3_bin") "code") (scan "people"))))
  (check-regexp-match #rx"\\(fg_key_utf8mb3_general_ci\\(_l[0-9]+.word\\) = _r[0-9]+.name__k\\)"
                      (cq '(project ("id") (join (scan "words") (scan "people") (= (collate (col "l" "word") "utf8mb3_general_ci") (col "r" "name"))))))
  (check-regexp-match #rx"\\(nick__k IN \\(fg_key_utf8mb3_general_ci\\(\\$1\\), NULL\\)\\)"
                      (cq '(filter (in "nick" ((param "p" "text") null)) (scan "people"))))
  ;; DISTINCT, GROUP BY and a fixpoint dedupe by key; plain columns are unchanged
  (check-regexp-match #rx"^SELECT MIN\\(_d0.name COLLATE \"C\"\\) AS name, _d0.id FROM .* GROUP BY fg_key_utf8mb3_general_ci\\(_d0.name\\), _d0.id$"
                      (cq '(distinct (project ("name" "id") (scan "people"))) '()))
  (check-regexp-match #rx"^SELECT DISTINCT _d0.word FROM" (cq '(distinct (project ("word") (scan "words"))) '()))
  (check-regexp-match #rx"^SELECT MIN\\(_g0.name COLLATE \"C\"\\) AS name, CAST\\(SUM\\(_g0.score\\) AS BIGINT\\) AS s FROM .* GROUP BY fg_key_utf8mb3_general_ci\\(_g0.name\\)$"
                      (cq '(group-sum ("name") "score" "s" (scan "people")) '()))
  (define reach '(fixpoint "reach" (project ("src" "dst") (scan "edges"))
                           (project ("src" "r_dst") (join (scan "reach") (project ("src" "dst") (scan "edges"))
                                                          (= (col "l" "dst") (col "r" "src"))))))
  (define rsql (cq reach '()))
  (check-regexp-match #rx"\nSELECT MIN\\(src COLLATE \"C\"\\) AS src, MIN\\(dst COLLATE \"C\"\\) AS dst FROM reach GROUP BY fg_key_utf8mb3_general_ci\\(src\\), fg_key_utf8mb3_general_ci\\(dst\\)$" rsql)
  (check-regexp-match #rx"\\(fg_key_utf8mb3_general_ci\\(_l[0-9]+.dst\\) = fg_key_utf8mb3_general_ci\\(_r[0-9]+.src\\)\\)" rsql)
  (check-exn #rx"SQLite collation is unsupported"
             (lambda () (render-sql-query '(filter (= "name" (param "p" "text")) (scan "people")) cs '(("p" "text")) 'sqlite)))
  ;; G2-39′: identity, defaults, the separate draw, changed rows, update-dirty, isolation
  (let ()
    (local-require (only-in "q-interp.rkt" dcol dtable))
    (check-equal? pg-isolation "read committed")
    (define ts (list (dtable "t" (list (dcol "id" '(int 32 #f) #f #f) (dcol "v" '(text "varchar" 3) #t "utf8mb4")
                                       (dcol "m" '(datetime 6) #t #f) (dcol "s" '(int 8 #f) #f #f))
                             '("id") '() '() '(("id" . identity) ("m" . db-clock) ("s" . (lit "1"))))))
    (check-equal? (render-pg-keys ts)
                  (string-append "ALTER TABLE \"t\" ADD CONSTRAINT \"t_pkey\" PRIMARY KEY (\"id\");\n"
                                 "ALTER TABLE \"t\" ALTER COLUMN \"id\" ADD GENERATED BY DEFAULT AS IDENTITY;\n"
                                 "ALTER TABLE \"t\" ALTER COLUMN \"m\" SET DEFAULT statement_timestamp();\n"
                                 "ALTER TABLE \"t\" ALTER COLUMN \"s\" SET DEFAULT CAST('1' AS smallint);\n"))
    (check-equal? (render-pg-setval ts)
                  '("SELECT setval(pg_get_serial_sequence('\"t\"', 'id'), coalesce(max(\"id\"), 0) + 1, false) FROM \"t\""))
    (define-values (isql ips ipre) (render-pg-dml ts '(insert "t" ("v") (("ab"))) #:result? #t))
    (check-equal? ipre "SELECT nextval(pg_get_serial_sequence('\"t\"', 'id'))")
    (check-equal? isql (string-append "WITH w AS (INSERT INTO \"t\" (\"id\", \"v\") VALUES (currval(pg_get_serial_sequence('\"t\"', 'id')), "
                                      "CAST($1 AS varchar)) RETURNING \"id\") SELECT count(*)::text, min(\"id\")::text, "
                                      "statement_timestamp()::text FROM w"))
    (check-equal? ips '("ab"))
    (check-exn #rx"multi-row" (lambda () (render-pg-dml ts '(insert "t" ("v") (("a") ("b"))))))
    (define-values (usql ups _p) (render-pg-dml ts '(update-dirty "t" (where (= "id" 1)) (assign ("v" (lit "x"))) (touch ("m" (db-clock))))))
    (check-equal? usql (string-append "UPDATE \"t\" SET \"v\" = CAST($2 AS varchar), \"m\" = CASE WHEN CAST(CAST($1 AS varchar) AS varchar(3))"
                                      " COLLATE \"C\" IS DISTINCT FROM \"v\" COLLATE \"C\" THEN statement_timestamp() ELSE \"m\" END"
                                      " WHERE (\"id\" = 1)"))
    (check-equal? ups '("x" "x"))
    (define-values (rsql _rp _rp2) (render-pg-dml ts '(update "t" (where (= "id" 1)) (assign ("s" (lit "1")))) #:result? #t))
    (check-equal? rsql (string-append "WITH w AS (UPDATE \"t\" SET \"s\" = CAST($1 AS smallint) WHERE (\"id\" = 1) RETURNING "
                                      "(old.\"s\" IS DISTINCT FROM new.\"s\") AS ch) SELECT (count(*) FILTER (WHERE ch))::text, "
                                      "NULL, statement_timestamp()::text FROM w"))))

(module+ test
  ;; G2-40′: the lock lowering. Two int4 keys; SQLite unsupported; the bounded wait and its restore
  ;; on both paths; one runner line per step, numbered as q-tx-locks numbers them.
  (check-equal? (pg-lock-key 1 7) "1, 7")
  (check-exn #rx"unsupported on sqlite" (lambda () (render-lock-ddl 'sqlite)))
  (require (only-in "q-interp.rkt" dcol dtable))
  (define lddl (render-lock-ddl 'pg))
  (check-regexp-match #rx"PERFORM pg_advisory_lock\\(t, p\\);" lddl)
  (check-false (regexp-match? #rx"xact" lddl))
  (check-equal? (length (regexp-match* #rx"set_config\\('lock_timeout', saved, true\\)" lddl)) 2)
  (check-regexp-match #rx"EXCEPTION WHEN lock_not_available THEN" lddl)
  (define lsch (list (dtable "t" (list (dcol "id" '(int 32 #f) #f #f)) '("id") '() '() '())))
  (define tpls '(("seq" 1 0 100 200)))
  (check-equal? (render-pg-op lsch tpls '((savepoint) (lock "seq" 7) (fail (insert "t" ("id") (("1")))) (release) (rollback-to)))
                (list "TX\t1\tSAVEPOINT q_op"
                      "LOCK\t2\tSELECT q_lock($1::int4, $2::int4, $3::int4)\t3\t1\t7\t200"
                      "STMT\t3\t-\t-\t-\t-\tINSERT INTO \"t\" (\"id\") VALUES (CAST($1 AS integer))\t1\t1"
                      "TX\t4\tRELEASE SAVEPOINT q_op"
                      "TX\t5\tROLLBACK TO SAVEPOINT q_op; RELEASE SAVEPOINT q_op"))
  (check-exn #rx"outside the declared int4 template" (lambda () (render-pg-op lsch tpls '((lock "seq" 101)))))
  (check-exn #rx"outside the declared int4 template" (lambda () (render-pg-op lsch '(("seq" 1 0 100 0)) '((lock "seq" 1)))))
  (check-exn #rx"no template" (lambda () (render-pg-op lsch tpls '((lock "x" 1))))))

;; ---------------------------------------------------------------------------
;; G2-24′ order, limit and keyset (G2-DAG-PG row G2-24′; G2-DESIGN §3.4; semantics q-interp order-top)
;; ---------------------------------------------------------------------------
;; An enum column (q-schema enum-type) is a native PostgreSQL enum, labels in declaration order, so
;; PG's ORDER BY is declaration order (corpus 7b); SQLite has none (unsupported).
(define (enum-ddl schema name)
  (string-append*
   (for*/list ([t (q-schema-tables schema)] [c (q-table-cols t)] #:when (type-enum-labels (q-col-type c)))
     (when (eq? name 'sqlite) (error 'q-render "enum columns are unsupported on sqlite (G2-24′): ~a" (q-col-name c)))
     (format "CREATE TYPE ~a AS ENUM (~a);\n" (enum-type-name (q-table-name t) (q-col-name c))
             (string-join (map sql-string (type-enum-labels (q-col-type c))) ", ")))))
(define (col-type-sql tname c name)
  (if (type-enum-labels (q-col-type c)) (enum-type-name tname (q-col-name c)) (sql-type-name (q-col-type c) name)))

;; A key's direction and NULL placement in the scan order (the order for after / order-by / limit,
;; its reverse for before): NULL sorts first iff it is lowest (nulls_low, the default) and the key
;; ascends.
(define (key-scan k back?)
  (define desc? (not (eq? (eq? (op-sym (cadr k)) 'desc) back?)))
  (define low? (not (and (pair? (cddr k)) (eq? (op-sym (caddr k)) 'nulls_high))))
  (values desc? (eq? low? (not desc?))))

;; The sort expression: a collated column (no_ctl, q-rules order-total) by its key under "C", plain
;; text by code point (COLLATE "C"; SQLite's BINARY), an enum (PG) and an int by the value.
(define (order-expr c sql dialect)
  (define coll (coll-of c))
  (cond [coll (no-sqlite-collation! dialect "ORDER BY a collated column") (render-key coll sql)]
        [(and (eq? (q-col-type c) 'text) (eq? dialect 'pg)) (format "~a COLLATE \"C\"" sql)]
        [else sql]))

;; The keyset successor predicate, a Q-IR predicate over the key columns and the cursor params `cur`
;; (one per key): rows strictly after (side 'after) or before ('before) the cursor in the order
;; `keys`. q-rules keyset-total admits at most one nullable key, the leading one; the keyset lemma
;; (q-rules) proves this predicate equal to q-interp's keyset meaning under Q-sym. The NOT NULL
;; part is SQL's row comparison over each maximal run of keys with one scan direction (the PG row
;; form, an index condition); the leading key's NULLs are explicit branches, guarded on its cursor
;; param, FG's four cases [V CursorPaginator.php:229-323] for (created desc nulls_low, id desc).
(define (keyset-pred keys side cur lead-null?)
  (define ks (for/list ([k keys]) (let-values ([(desc? _nf) (key-scan k (eq? side 'before))]) (cons (car k) desc?))))
  (define (conj xs) (if (null? (cdr xs)) (car xs) (list 'and (car xs) (conj (cdr xs)))))
  (define (chain ks ps)
    (define d (cdar ks))
    (define n (or (for/first ([k ks] [i (in-naturals)] #:unless (eq? (cdr k) d)) i) (length ks)))
    (define cmp (list (if d 'row< 'row>) (map car (take ks n)) (take ps n)))
    (if (= n (length ks))
        cmp
        (list 'or cmp (list 'and (conj (for/list ([k (take ks n)] [p (take ps n)]) (list '= (car k) p)))
                            (chain (drop ks n) (drop ps n))))))
  (define full (chain ks cur))
  (cond
    [(not lead-null?) full]
    [else
     (define c1 (caar ks))
     (define p1 (car cur))
     (define rest (chain (cdr ks) (cdr cur)))
     (define-values (_d nf?) (key-scan (car keys) (eq? side 'before)))
     (define p-nn (if (not nf?)
                      `(or ,full (is-null ,c1))                          ; NULLs last, non-NULL cursor (FG forward; QM-20a)
                      full))                                             ; NULLs first, non-NULL cursor (FG backward; QM-20c)
     (define p-null (if (not nf?)
                        `(and (is-null ,c1) ,rest)                       ; NULLs last, NULL cursor (FG forward; QM-20b)
                        `(or (not-null ,c1) (and (is-null ,c1) ,rest)))) ; NULLs first, NULL cursor (FG backward; QM-20d)
     `(or (and (not-null ,p1) ,p-nn) (and (is-null ,p1) ,p-null))]))
