#lang rosette
(require racket/match
         racket/list
         racket/set
         "sequent.rkt"
         "diagnostics.rkt"
         "vc-scope.rkt"
         "q-schema.rkt"
         (only-in "q-interp.rkt" op-sym resolve-single-col resolve-join-col
                  dml-eval dml-where dtable-name dtable-cols dcol-name dcol-type dcol-nullable? sql-null?
                  col-index-and-spec join-output-cols q-interp krow krow-mult)
         (only-in "q-dom.rkt" make-Q-sym)
         (only-in "q-coll.rkt" coll-named coll-kind coll-pad?)
         (only-in "q-render.rkt" keyset-pred)
         "q-core.rkt")

(provide schema-check
         no-zero-date-literal
         no-int-slash
         no-is-null-on-not-null
         coll-explicit
         opaque-store
         ascii-required
         coll-fixpoint-step
         no-pii-leak
         context-isolation
         check-query
         q-rules
         derive-query
         check-query-policy
         params-refined
         like-param-refined
         no-div-in-dml
         unsigned-arith-proved
         check-dml-policy
         no-offset-literal
         order-total
         fd-group
         enum-agg-order)

(define fixed-scopes '("public" "analytics" "admin"))

;; A query touches one database (G2-27, MD-01; G2-LANGUAGE §4.1): tables declared in two
;; databases do not type. Bindings the schema does not declare (fixpoint/CTE) carry none.
(define (single-database! ast schema)
  (define dbs (remove-duplicates
               (filter-map (lambda (t) (schema-table-db schema t))
                           (sort (set->list (query-referenced-tables ast)) string<?))))
  (when (> (length dbs) 1)
    (parameterize ([current-stage "query-sequent"] [current-rule "single-database"] [current-expr (~s ast)])
      (raise-diagnostic (format "query touches more than one database: ~a" dbs) (hasheq 'databases dbs)))))

(define (reject rule ast msg)
  (parameterize ([current-stage "query-sequent"] [current-rule rule] [current-expr (~s ast)])
    (raise-diagnostic msg)))

;; Rule:No-Zero-Date-Literal (G2-20; G2-DESIGN §3.6 1525, §6.2; G2-LANGUAGE §8.1).
;; A literal date with a zero year, month or day (`0000-00-00`, `2024-00-10`, ...)
;; anywhere in a query is rejected: under the S0 sql_mode MySQL refuses to compare
;; with one (ERROR 1525). Q-IR has no date type and no text literal yet, so such a
;; string could only be read as a column reference; this rule names the ban before
;; typing does. The pattern also covers a datetime's date part.
;; TODO(date type, owner of the 1525 row): once Q-IR has a typed date literal, add a
;; QM-27 case where this ban is the ONLY rejection (today schema-check also rejects).
(define (zero-date-literal? x)
  (and (string? x)
       (let ([m (regexp-match #px"^([0-9]{4})-([0-9]{2})-([0-9]{2})(?:[ T].*)?$" x)])
         (and m (or (equal? (cadr m) "0000") (equal? (caddr m) "00") (equal? (cadddr m) "00"))))))

(define-rule (no-zero-date-literal G recur) (list 'no-zero-date-literal ast) ()
  => (begin
       (let walk ([x ast])
         (cond [(pair? x) (walk (car x)) (walk (cdr x))]
               [(zero-date-literal? x)
                (reject "no-zero-date-literal" ast (format "zero-date literal ~s (MySQL 1525 under S0)" x))]))
       (term 'q-zero-date-ok #t)))

;; Rule:No-Int-Slash (G2-21′; G2-DESIGN §2 "Q-IR has no `/` on ints", §6.2; Critic C14, QM-29).
;; Integer `/` means different things per engine (MySQL decimal 7/2 = 3.5000, PG and SQLite
;; truncation), so Q-IR has no `/`: a form headed by `/` anywhere in a query is rejected, before
;; typing would call it an unknown operator. Integer division, when it is added, is its own
;; operator with a defined sign convention.
(define (int-slash-form? x)
  (and (pair? x) (eq? (op-sym (car x)) '/)))

(define-rule (no-int-slash G recur) (list 'no-int-slash ast) ()
  => (begin
       (let walk ([x ast])
         (when (int-slash-form? x)
           (reject "no-int-slash" ast (format "integer `/` in a query: ~s (Q-IR has no `/`)" x)))
         (when (pair? x) (walk (car x)) (walk (cdr x))))
       (term 'q-int-slash-ok #t)))

;; Rule:No-Is-Null-On-Not-Null (G2-20; G2-DESIGN §3.2, Critic C18, amendment A9).
;; is-null / not-null may test only a column whose DERIVED nullability, in the
;; relation the predicate reads, is nullable: a nullable base column, or any column
;; NULL-extended by a left-join (so the anti-join `left-join ... where r.id is-null`
;; is accepted). On a NOT NULL column MySQL's `IS NULL` matches zero dates. The
;; derived columns are q-core's typing (infer-q-schema); an ON predicate sees each
;; side's own columns. not-null is held to the same rule as the DSL kernel's
;; [not-null A] (lang/shen/kernel/terms.shen, KX-1).
(define (null-test-refs p)
  (match p
    [(list (app op-sym (or 'is-null 'not-null)) a) (list a)]
    [(list (app op-sym _) args ...) (append-map null-test-refs args)]
    [_ '()]))

(define-rule (no-is-null-on-not-null G recur) (list 'no-is-null-on-not-null ast schema params) ()
  => (let walk ([node ast] [sch schema])
       (define (column-ref! ref)
         (unless (or (string? ref) (and (pair? ref) (eq? (op-sym (car ref)) 'col)))
           (reject "no-is-null-on-not-null" ast (format "is-null / not-null operand must be a column: ~s" ref))))
       (define (bad ref c)
         (when (q-col-not-null? c)
           (reject "no-is-null-on-not-null" ast
                   (format "is-null / not-null on NOT NULL column ~a (derived nullability)" (q-col-name c)))))
       (match node
         [(list (app op-sym 'filter) pred rel)
          (define cols (infer-q-schema rel sch params))
          (for ([r (null-test-refs pred)])
            (column-ref! r)
            (define-values (_i c) (resolve-single-col r cols))
            (bad r c))
          (walk rel sch)]
         [(list (app op-sym (or 'join 'left-join)) l r on)
          (define lcols (infer-q-schema l sch params))
          (define rcols (infer-q-schema r sch params))
          (for ([x (null-test-refs on)])
            (column-ref! x)
            (define-values (_s _i c) (resolve-join-col x lcols rcols))
            (bad x c))
          (walk l sch)
          (walk r sch)]
         [(list (app op-sym (or 'project 'distinct 'group-sum 'group 'order-by 'limit 'keyset)) _ ... rel) (walk rel sch)]
         [(list (app op-sym 'union-all) l r) (walk l sch) (walk r sch)]
         [(list (app op-sym 'fixpoint) name base step)
          (walk base sch)
          (walk step (schema-extend sch (q-table name (infer-q-schema base sch params))))]
         [_ (void)])
       (term 'q-null-test-ok #t)))

;; ---- G2-22b′ collation judgments (G2-DAG-PG row G2-22b′, erratum E-12; G2-DESIGN §1.3, §3.3) ----
;; coll-uses lists every place a query compares or dedupes text, with the derived columns:
;;   (list 'cmp operands in-step?)  an = != or `in` in a filter or join ON (in-step?: inside a
;;                         fixpoint step); each operand is (list 'explicit coll col-or-#f) for (collate e c)
;;                         (col: the column under e's collates, at any depth; the outer c decides, as
;;                         q-interp), (list 'column col) for a column, or (list 'other) for a param/literal/NULL;
;;   (list 'dedupe cols)   distinct (every column), group-sum (its key columns), fixpoint (every column).
(define (pred-cmps pred resolve)
  (define (operand e)
    (match e
      [(list (app op-sym 'collate) inner (? string? c))
       (list 'explicit (string->symbol c) (match (operand inner) [(list 'column col) col] [(list 'explicit _ col) col] [_ #f]))]
      [(? string?) (list 'column (resolve e))]
      [(list (app op-sym 'col) _ ...) (list 'column (resolve e))]
      [_ (list 'other)]))
  (let walk ([p pred])
    (match p
      [(list (app op-sym (or '= '!=)) a b) (list (list 'cmp (list (operand a) (operand b))))]
      [(list (app op-sym 'in) a (? list? ms)) (list (list 'cmp (cons (operand a) (map operand ms))))]
      [(list (app op-sym 'contains) a b) (list (list 'cmp (list (operand a) (operand b))))]
      [(list (app op-sym (or 'and 'or)) a b) (append (walk a) (walk b))]
      [(list (app op-sym 'not) a) (walk a)]
      [_ '()])))

(define (coll-uses ast schema params #:in-step [in-step? #f])
  (let walk ([node ast] [sch schema])
    (match node
      [(list (app op-sym 'filter) pred rel)
       (define cols (infer-q-schema rel sch params))
       (append (map (lambda (u) (append u (list in-step?)))
                    (pred-cmps pred (lambda (r) (let-values ([(_i c) (resolve-single-col r cols)]) c))))
               (walk rel sch))]
      [(list (app op-sym (or 'join 'left-join)) l r on)
       (define lcols (infer-q-schema l sch params))
       (define rcols (infer-q-schema r sch params))
       (append (map (lambda (u) (append u (list in-step?)))
                    (pred-cmps on (lambda (x) (let-values ([(_s _i c) (resolve-join-col x lcols rcols)]) c))))
               (walk l sch) (walk r sch))]
      [(list (app op-sym 'distinct) rel)
       (cons (list 'dedupe (infer-q-schema rel sch params)) (walk rel sch))]
      [(list (app op-sym (or 'group-sum 'group)) keys _ _ rel)
       (define cols (infer-q-schema rel sch params))
       (cons (list 'dedupe (filter (lambda (c) (member (q-col-name c) keys)) cols)) (walk rel sch))]
      [(list (app op-sym 'project) _ rel) (walk rel sch)]
      ;; G2-24′: the keys of an order compare text, as a dedupe does (opaque-store, ascii-required)
      [(list (app op-sym (or 'order-by 'limit 'keyset)) _ ... rel)
       (define keys (match node [(list _ _ (list _ ks _)) #:when (eq? (op-sym (car node)) 'limit) ks] [(list _ ks _ ...) ks]))
       (define cols (infer-q-schema rel sch params))
       (cons (list 'dedupe (filter (lambda (c) (assoc (q-col-name c) keys)) cols)) (walk rel sch))]
      [(list (app op-sym 'union-all) l r) (append (walk l sch) (walk r sch))]
      [(list (app op-sym 'fixpoint) name base step)
       (define bcols (infer-q-schema base sch params))
       (cons (list 'dedupe (infer-q-schema node sch params))
             (append (walk base sch)
                     (coll-uses step (schema-extend sch (q-table name bcols)) params #:in-step #t)))]
      [_ '()])))

;; the collation a text column is compared under implicitly: its own, or 'exact for plain text
(define (implicit-coll c) (or (type-collation (q-col-type c)) 'exact))
(define (text-col? c) (and c (text-type? (q-col-type c))))

;; Rule:Coll-Explicit (G2-22b′, QM-11′; erratum E-12 replaces MySQL's coercibility and 1267). Two
;; different collations in one comparison are a type error without an explicit `collate`: the
;; implicit collations of its text columns must agree, unless one explicit (collate e c) decides; two
;; explicit collations that differ are an error too. A parameter takes the comparison's collation.
(define-rule (coll-explicit G recur) (list 'coll-explicit ast schema params) ()
  => (begin
       (for ([u (coll-uses ast schema params)] #:when (eq? (car u) 'cmp))
         (define ops (cadr u))
         (define explicit (remove-duplicates (for/list ([o ops] #:when (eq? (car o) 'explicit)) (cadr o))))
         (define implicit (remove-duplicates (for/list ([o ops] #:when (and (eq? (car o) 'column) (text-col? (cadr o))))
                                               (implicit-coll (cadr o)))))
         (when (> (length explicit) 1)
           (reject "coll-explicit" ast (format "two explicit collations ~a in one comparison" explicit)))
         (when (and (null? explicit) (> (length implicit) 1))
           (reject "coll-explicit" ast (format "collations ~a compared without an explicit collate" implicit))))
       (term 'q-coll-explicit-ok #t)))

;; Rule:Opaque-Store (G2-22b′, QM-30; G2-DESIGN §1.3). An `opaque_store` column has storage
;; semantics only: it is never compared (= != in, or inside a collate) nor deduped (distinct,
;; group-sum key, fixpoint).
(define (opaque? c) (and c (memq 'opaque_store (q-col-domains c)) #t))
(define-rule (opaque-store G recur) (list 'opaque-store ast schema params) ()
  => (begin
       (for ([u (coll-uses ast schema params)])
         (define cols
           (if (eq? (car u) 'cmp)
               (for/list ([o (cadr u)] #:when (memq (car o) '(column explicit))) (if (eq? (car o) 'column) (cadr o) (caddr o)))
               (cadr u)))
         (for ([c cols] #:when (opaque? c))
           (reject "opaque-store" ast (format "opaque_store column ~a is compared or deduped" (q-col-name c)))))
       (term 'q-opaque-ok #t)))

;; Rule:Ascii-Required (G2-22b′, QM-31; G2-DESIGN §1.3). utf8mb4_unicode_ci and utf8mb4_0900_ai_ci
;; have no concrete table (q-coll kind `ascii`): a column compared or deduped under one of them must
;; carry the `ascii` (or `ascii_alnum`) domain. (The `no_ctl` half, an ORDER BY / keyset / range key
;; under a PAD collation, is G2-24′'s order-total.)
(define (ascii-kind? coll) (and (symbol? coll) (not (eq? coll 'exact)) (eq? (coll-kind (coll-named coll)) 'ascii)))
(define (ascii-dom? c) (and (or (memq 'ascii (q-col-domains c)) (memq 'ascii_alnum (q-col-domains c))) #t))
(define-rule (ascii-required G recur) (list 'ascii-required ast schema params) ()
  => (begin
       (for ([u (coll-uses ast schema params)])
         (define needs
           (if (eq? (car u) 'cmp)
               (let* ([ops (cadr u)]
                      [ex (for/first ([o ops] #:when (eq? (car o) 'explicit)) (cadr o))]
                      [im (for/first ([o ops] #:when (and (eq? (car o) 'column) (type-collation (q-col-type (cadr o)))))
                            (type-collation (q-col-type (cadr o))))]
                      [coll (or ex im)])
                 (if (ascii-kind? coll)
                     (filter text-col? (for/list ([o ops] #:when (memq (car o) '(column explicit)))
                                         (if (eq? (car o) 'column) (cadr o) (caddr o))))
                     '()))
               (filter (lambda (c) (ascii-kind? (type-collation (q-col-type c)))) (cadr u))))
         (for ([c needs] #:unless (ascii-dom? c))
           (reject "ascii-required" ast
                   (format "column ~a is compared or deduped under an `ascii` collation without the ascii domain" (q-col-name c)))))
       (term 'q-ascii-ok #t)))

;; the collation a comparison (coll-uses 'cmp operands) runs at: an explicit (collate e c) on ANY operand,
;; else a collated column operand's own, else #f (exact). It equals q-interp compare-type / q-render
;; compare-coll ONLY because q-core types `in` members as plain (no collate member) and coll-explicit
;; rejects two different explicit collations; so the first explicit one is the comparison's.
(define (cmp-coll ops)
  (or (for/first ([o ops] #:when (eq? (car o) 'explicit)) (cadr o))
      (for/first ([o ops] #:when (and (eq? (car o) 'column) (cadr o) (type-collation (q-col-type (cadr o)))))
        (type-collation (q-col-type (cadr o))))))

;; Rule:Coll-Fixpoint-Step (G2-22b′; key-class representative, q-interp class-rep). PostgreSQL's
;; recursive UNION keeps every raw member of a key class, q-interp's fixpoint one representative per
;; class per step. They reach the same classes, and the same per-column code point minimum, only if
;; the step cannot tell members of a class apart. So inside a fixpoint step every comparison runs at
;; the collation of each collated column it reads: for each in-step = != `in`, the comparison's
;; collation (cmp-coll: an explicit collate on any operand, else the implicit one) must equal the own
;; collation of every collated column operand, whether referenced plainly or under a collate. A collate
;; on a parameter, a literal or a plain-text column that sets a finer collation is rejected too.
(define-rule (coll-fixpoint-step G recur) (list 'coll-fixpoint-step ast schema params) ()
  => (begin
       (for ([u (coll-uses ast schema params)] #:when (and (eq? (car u) 'cmp) (caddr u)))
         (define coll (cmp-coll (cadr u)))
         (for ([o (cadr u)])
           (define c (case (car o) [(column) (cadr o)] [(explicit) (caddr o)] [else #f]))
           (define own (and c (type-collation (q-col-type c))))
           (when (and own (not (eq? own coll)))
             (reject "coll-fixpoint-step" ast
                     (format "collated column ~a compared under ~a inside a fixpoint step" (q-col-name c) coll)))))
       (term 'q-coll-fixpoint-ok #t)))

;; Rule:Like-Param-Refined (G2-26′, QM-34; G2-DESIGN §3.8, §6.2). The pattern of every (contains e p)
;; is a parameter declared with the LR-09 refinement, the object form
;; {"name": N, "type": "text", "refine": "like-param-refined"} (params-refined): its values are
;; [A-Za-z0-9]{1,10} (legacy LR-09, policy refuse), with no space and no LIKE metacharacter, which is
;; what makes the unescaped LIKE, q-coll's matcher and the PG strpos lowering agree.
(define (params-refined params)
  (for/list ([p params] #:when (and (hash? p) (equal? (hash-ref p 'refine #f) "like-param-refined")))
    (hash-ref p 'name)))

(define-rule (like-param-refined G recur) (list 'like-param-refined ast refined) ()
  => (begin
       (let walk ([x ast])
         (match x
           [(list (app op-sym 'contains) _ b)
            (match b
              [(list (app op-sym 'param) (app (lambda (n) (if (symbol? n) (symbol->string n) n)) n) _)
               #:when (member n refined)
               (void)]
              [_ (reject "like-param-refined" ast
                         (format "contains pattern ~s is not a parameter with the LR-09 refinement (like-param-refined)" b))])]
           [(? pair?) (walk (car x)) (walk (cdr x))]
           [_ (void)]))
       (term 'q-like-param-ok #t)))

(define-rule (schema-check G recur) (list 'schema-check ast schema params) ()
  => (let ([cols (with-diagnostics "query-sequent" "schema-check" (~s ast)
                   (fresh-vc (infer-q-schema ast schema params)))])
       (single-database! ast schema)
       (term 'q-cols cols)))

;; A scope is one of fixed-scopes or a context entry the schema declares with a key tag (G2-27);
;; an untagged entry (an actor) is a parameter, not a scope.
(define (check-scope! scope schema ast)
  (define ctx (and (string? scope) (schema-context schema scope)))
  (unless (or (member scope fixed-scopes) (and ctx (q-context-tag ctx)))
    (parameterize ([current-stage "query-sequent"] [current-rule "scope"] [current-expr (~s ast)])
      (raise-diagnostic (format "unknown query scope: ~s" scope)))))

;; Rule:No-PII-Leak
;; Statically rejects projecting any pii-tagged column in public or analytics scope.
(define-rule (no-pii-leak G recur) (list 'no-pii-leak scope cols ast schema) ()
  => (begin
       (check-scope! scope schema ast)
       (when (member scope '("public" "analytics"))
         (define pii-cols
           (for/list ([c cols] #:when (col-has-tag? c "pii"))
             (q-col-name c)))
         (unless (null? pii-cols)
           (parameterize ([current-stage "query-sequent"]
                          [current-rule "no-pii-leak"]
                          [current-expr (~s ast)])
             (raise-diagnostic
              (format "query in ~a scope leaks PII column(s): ~a" scope pii-cols)
              (hasheq 'scope scope 'pii_columns pii-cols)))))
       (term 'q-pii-ok #t)))

;; Rule:Context-Isolation (G2-27; was Rule:Tenant-Isolation)
;; Semantic non-interference over the scope's declared context key, via Rosette K-relation
;; equivalence across DB_1 / DB_2. Fixed scopes carry none.
(define-rule (context-isolation G recur) (list 'context-isolation scope ast schema params) ()
  => (let ([ctx (and (string? scope) (schema-context schema scope))])
       (when ctx
         (verify-noninterference ast schema params ctx))
       (term 'q-isolation-ok #t)))

;; ---- G2-24′ order judgments (G2-DAG-PG row G2-24′; G2-DESIGN §3.4, §6.2; G2-LANGUAGE §8.1, §8.3) ----
;; Rule:No-Offset-Literal (QM-26; G2-LANGUAGE §8.1, DSL-KERNEL static bans, DIALECT §13). A datetime
;; literal with a UTC offset ('2024-05-01 10:00:00+05:00', '...Z') anywhere in a query is rejected:
;; MySQL applies the offset to a DATETIME and PG's ::timestamp drops it. As no-zero-date-literal,
;; Q-IR has no datetime literal yet, so this rule names the ban before typing does.
(define (offset-literal? x)
  (and (string? x)
       (regexp-match? #px"^[0-9]{4}-[0-9]{2}-[0-9]{2}[ T][0-9]{2}:[0-9]{2}(:[0-9]{2}(\\.[0-9]+)?)?(Z|[+-][0-9]{2}(:?[0-9]{2})?)$" x)))

(define-rule (no-offset-literal G recur) (list 'no-offset-literal ast) ()
  => (begin
       (let walk ([x ast])
         (cond [(pair? x) (walk (car x)) (walk (cdr x))]
               [(offset-literal? x)
                (reject "no-offset-literal" ast (format "datetime literal with a UTC offset ~s" x))]))
       (term 'q-offset-ok #t)))

;; Derived uniqueness (G2-DESIGN §3.4 keyset-total item 1): column-name sets unique in q's result. A
;; scan has its primary key; filter keeps it; project keeps a key whose every column it keeps (renamed);
;; distinct adds every column; group-sum its keys; a join the pairs of both sides' keys (so a join
;; through a link table needs the link's key); union-all none; a fixpoint (deduped) every column.
(define (unique-keys q sch params)
  (match q
    [(list (app op-sym 'scan) t)
     (define pk (for/list ([c (q-table-cols (schema-table sch t))] #:when (q-col-pk? c)) (q-col-name c)))
     (if (null? pk) '() (list pk))]
    [(list (app op-sym 'filter) _ rel) (unique-keys rel sch params)]
    [(list (app op-sym 'project) items rel)
     (define ren (for/list ([it items]) (match it [(list _ src dst) (cons src dst)] [src (cons src src)])))
     (filter-map (lambda (k) (and (andmap (lambda (n) (assoc n ren)) k) (map (lambda (n) (cdr (assoc n ren))) k)))
                 (unique-keys rel sch params))]
    [(list (app op-sym 'distinct) rel)
     (cons (map q-col-name (infer-q-schema rel sch params)) (unique-keys rel sch params))]
    [(list (app op-sym (or 'group-sum 'group)) keys _ _ _) (list keys)]
    [(list (app op-sym (or 'join 'left-join)) l r _)
     (define lcols (infer-q-schema l sch params))
     (define rcols (infer-q-schema r sch params))
     (define rname (for/hash ([c rcols] [o (drop (join-output-cols lcols rcols) (length lcols))])
                     (values (q-col-name c) (q-col-name o))))
     (for*/list ([lk (unique-keys l sch params)] [rk (unique-keys r sch params)])
       (append lk (map (lambda (n) (hash-ref rname n)) rk)))]
    [(list (app op-sym 'fixpoint) _ _ _) (list (map q-col-name (infer-q-schema q sch params)))]
    [_ '()]))

(define (nested-order? q)
  (match q
    [(list (app op-sym (or 'order-by 'limit 'keyset)) _ ...) #t]
    [(list (app op-sym (or 'filter 'project 'distinct 'group-sum 'group)) _ ... rel) (nested-order? rel)]
    [(list (app op-sym (or 'join 'left-join)) l r _) (or (nested-order? l) (nested-order? r))]
    [(list (app op-sym 'union-all) l r) (or (nested-order? l) (nested-order? r))]
    [(list (app op-sym 'fixpoint) _ b st) (or (nested-order? b) (nested-order? st))]
    [_ #f]))

;; The keyset lemma (G2-DESIGN §3.4) for this keyset's order: under Q-sym at bound 1 (one symbolic
;; row of the key columns' types and nullability; a symbolic cursor, NULL or not on a nullable key),
;; q-interp keeps the row under the predicate q-render prints (keyset-pred) exactly when its keyset
;; meaning does (strictly after / before the cursor). Proved by Z3 per query; the bound is the
;; obligation's (a one-row property).
(define (keyset-lemma! ast cols)
  (match-define (list _ keys (list side cur ...) _ _ _) ast)
  (define kcols
    (for/list ([k keys])
      (define-values (_i c) (col-index-and-spec cols (car k)))
      (q-col (q-col-name c) (q-col-type c) (q-col-not-null? c) '() #f #f (q-col-domains c))))
  (define sch (q-schema (list (q-table "ks" kcols)) (hash "ks" (q-table "ks" kcols)) (hash "ks" "tenant") (hash)))
  (define (sym-cell nullable?)
    (define-symbolic* v integer?)
    (define-symbolic* n boolean?)
    (if nullable? (if n 'null v) v))
  (define row (krow (for/list ([c kcols]) (sym-cell (not (q-col-not-null? c)))) 1))
  (define env (for/hash ([p cur] [c kcols]) (values (cadr p) (sym-cell (not (q-col-not-null? c))))))
  (define Q (make-Q-sym 1))
  (define (mult q) (krow-mult (car (q-interp Q q (hash "ks" (list row)) sch env))))
  (define lead-null? (not (q-col-not-null? (car kcols))))
  (define sol
    (fresh-vc
     (verify (assert (= (mult `(keyset ,keys (,side ,@cur) 1 0 (scan "ks")))
                        (mult `(filter ,(keyset-pred keys (op-sym side) cur lead-null?) (scan "ks"))))))))
  (unless (unsat? sol)
    (reject "keyset-lemma" ast (format "the rendered successor predicate differs from the keyset meaning: ~a" sol))))

;; Rule:Order-Total (G2-24′; G2-DESIGN §3.4, §6.2 keyset-total, limit-needs-total-order; Critic C14,
;; C16). order-by, limit and keyset stand only at the top of a query (order-top). Their keys must make a
;; total order, because the order is observable and changing the projection changed which rows a
;; non-total LIMIT returned (DIALECT §12): the key columns contain a derived unique key whose columns
;; are all NOT NULL. A key is an int, a plain text, an enum or a collated text that the collation can
;; order (no_ctl, or ascii_alnum, under a PAD collation, where pad-compare and the __k order agree;
;; ascii_alnum under an `ascii` collation, G2-DESIGN §1.3); never a bool or opaque_store. A keyset
;; key is an int or a collated text; at most one is nullable, the leading one, and it says
;; nulls_low or nulls_high (keyset-total item 2: a row comparison drops NULL rows, DIALECT §11). Each
;; keyset's lemma is proved (keyset-lemma!).
(define-rule (order-total G recur) (list 'order-total ast schema params) ()
  => (let* ([kind (op-sym (car ast))]
            [ordered? (memq kind '(order-by limit keyset))])
       (define-values (keys rel)
         (match ast
           [(list (app op-sym 'limit) _ (list _ keys rel)) (values keys rel)]
           [(list _ keys _ ... rel) #:when ordered? (values keys rel)]
           [_ (values #f ast)]))
       (when (nested-order? (if ordered? rel ast))
         (reject "order-top" ast "order-by, limit and keyset stand only at the top of a query"))
       (when ordered?
         (define cols (infer-q-schema rel schema params))
         (define names (map car keys))
         (for ([k keys] [i (in-naturals)])
           (define-values (_i c) (col-index-and-spec cols (car k)))
           (define t (q-col-type c))
           (define coll (type-collation t))
           (define doms (q-col-domains c))
           (unless (or (eq? t 'int) (text-type? t) (type-enum-labels t))
             (reject "order-key-type" ast (format "order key ~a has type ~a" (car k) t)))
           (when (and coll (not (if (eq? (coll-kind (coll-named coll)) 'ascii)
                                    (memq 'ascii_alnum doms)
                                    (or (not (coll-pad? (coll-named coll))) (memq 'no_ctl doms) (memq 'ascii_alnum doms)))))
             (reject "order-key-domain" ast (format "order key ~a under ~a needs no_ctl (ascii_alnum under an ascii collation)" (car k) coll)))
           (when (eq? kind 'keyset)
             (unless (or (eq? t 'int) coll)
               (reject "keyset-total" ast (format "keyset key ~a must be an int or a collated text" (car k))))
             (unless (q-col-not-null? c)
               (unless (= i 0) (reject "keyset-total" ast (format "nullable keyset key ~a is not the leading key" (car k))))
               (unless (= (length k) 3) (reject "keyset-total" ast (format "nullable keyset key ~a has no nulls_low / nulls_high" (car k)))))))
         (define total?
           (for/or ([uk (unique-keys rel schema params)])
             (for/and ([n uk]) (and (member n names) (let-values ([(_i c) (col-index-and-spec cols n)]) (q-col-not-null? c))))))
         (unless total?
           (reject (case kind [(limit) "limit-needs-total-order"] [(keyset) "keyset-total"] [else "order-total"]) ast
                   (format "order keys ~a contain no derived NOT NULL unique key" names)))
         (when (eq? kind 'keyset) (keyset-lemma! ast cols)))
       (term 'q-order-ok #t)))

;; ---- G2-25′ aggregate judgments (G2-DAG-PG row G2-25′; G2-DESIGN §3.5; DSL-KERNEL `group`) ----
;; Functional dependencies of q's result, (LHS . RHS) column-name lists: a scan's primary key
;; determines every column (a PK is NOT NULL and unique under key_c, so key_c-equal PK values are one
;; row); filter and distinct keep q's; project keeps those whose LHS it keeps (renamed; RHS cut to
;; what it keeps); an inner join keeps both sides' (the right side renamed); a left join keeps the
;; left side's and only those right-side FDs whose LHS is non-empty and NOT NULL in every real right
;; row (a NULL-extended row is NULL across the right side, so its LHS is NULL there and in no real
;; row: the two never meet; an empty or nullable LHS would equate them); a group's keys determine its
;; output. Anything else (union-all, fixpoint) has none.
(define (fds q sch params)
  (match q
    [(list (app op-sym 'scan) t)
     (define cs (q-table-cols (schema-table sch t)))
     (define pk (for/list ([c cs] #:when (q-col-pk? c)) (q-col-name c)))
     (if (null? pk) '() (list (cons pk (map q-col-name cs))))]
    [(list (app op-sym (or 'filter 'distinct)) _ ... rel) (fds rel sch params)]
    [(list (app op-sym 'project) items rel)
     (define ren (for/list ([it items]) (match it [(list _ src dst) (cons src dst)] [src (cons src src)])))
     (define (rn ns) (append* (for*/list ([n ns] [p ren] #:when (equal? (car p) n)) (list (cdr p)))))
     (filter-map (lambda (fd) (and (andmap (lambda (n) (assoc n ren)) (car fd)) (cons (rn (car fd)) (rn (cdr fd)))))
                 (fds rel sch params))]
    [(list (app op-sym (and k (or 'join 'left-join))) l r _)
     (define lcols (infer-q-schema l sch params))
     (define rcols (infer-q-schema r sch params))
     (define rname (for/hash ([c rcols] [o (drop (join-output-cols lcols rcols) (length lcols))])
                     (values (q-col-name c) (q-col-name o))))
     (define (rn ns) (map (lambda (n) (hash-ref rname n)) ns))
     (define (survives? lhs)
       (or (eq? k 'join)
           (and (pair? lhs)
                (for/and ([n lhs]) (for/or ([c rcols]) (and (equal? (q-col-name c) n) (q-col-not-null? c)))))))
     (append (fds l sch params)
             (for/list ([fd (fds r sch params)] #:when (survives? (car fd))) (cons (rn (car fd)) (rn (cdr fd)))))]
    [(list (app op-sym (or 'group-sum 'group)) keys _ _ _) (list (cons keys (map q-col-name (infer-q-schema q sch params))))]
    [_ '()]))

;; The columns the keys determine: the least set holding the keys and closed under fds (saturation
;; over a finite set of names, so it terminates).
(define (fd-closure keys fs)
  (let loop ([d keys])
    (define d* (remove-duplicates (append d (append* (for/list ([fd fs] #:when (andmap (lambda (n) (member n d)) (car fd))) (cdr fd))))))
    (if (= (length d*) (length d)) d (loop d*))))

;; every (group ...) node of ast with the schema its input is typed under
(define (group-nodes ast schema params)
  (let walk ([node ast] [sch schema])
    (match node
      [(list (app op-sym 'group) _ _ _ rel) (cons (cons node sch) (walk rel sch))]
      [(list (app op-sym 'fixpoint) name base step)
       (append (walk base sch) (walk step (schema-extend sch (q-table name (infer-q-schema base sch params)))))]
      [(list (app op-sym (or 'join 'left-join)) l r _) (append (walk l sch) (walk r sch))]
      [(list (app op-sym 'union-all) l r) (append (walk l sch) (walk r sch))]
      [(list (app op-sym (or 'filter 'project 'distinct 'group-sum 'order-by 'limit 'keyset)) _ ... rel) (walk rel sch)]
      [_ '()])))

;; Rule:FD-Group (QM-24; G2-DESIGN §3.5 "Loose GROUP BY", the ONLY_FULL_GROUP_BY equivalent). A
;; group's dependent column (DEPS) must be determined by its keys (fd-closure over its input's fds).
;; A column that is neither a key, an aggregate nor determined shows an arbitrary row of the group in
;; MySQL (ONLY_FULL_GROUP_BY is off in prod, db-session.md:8) and PostgreSQL refuses it (42803); write
;; it as an aggregate instead. q-render adds DEPS to the GROUP BY, which splits no group of an admitted
;; query.
(define-rule (fd-group G recur) (list 'fd-group ast schema params) ()
  => (begin
       (for ([g (group-nodes ast schema params)])
         (match-define (cons (list _ keys deps _ rel) sch) g)
         (define d (fd-closure keys (fds rel sch params)))
         (for ([c deps] #:unless (member c d))
           (reject "fd-group" ast (format "group column ~a is neither a key, an aggregate nor determined by the keys ~a" c keys))))
       (term 'q-fd-group-ok #t)))

;; Rule:Enum-Agg-Order (QM-36; G2-DESIGN §3.5, A9, erratum E-9; DSL-KERNEL: no max/min on mysql-enum).
;; min/max over an ordered enum are rejected: MySQL's MIN/MAX compare an ENUM by its label while its
;; ORDER BY uses the declaration index, so the as-is meaning is not one order. (Range comparisons on an
;; enum, < <= > >=, do not type: q-core takes int operands only.)
(define-rule (enum-agg-order G recur) (list 'enum-agg-order ast schema params) ()
  => (begin
       (for ([g (group-nodes ast schema params)])
         (match-define (cons (list _ _ _ aggs rel) sch) g)
         (define cols (infer-q-schema rel sch params))
         (for ([a aggs])
           (match a
             [(list _ (list (app op-sym (and fn (or 'min 'max))) c))
              (define-values (_i sc) (col-index-and-spec cols c))
              (when (type-enum-labels (q-col-type sc))
                (reject "enum-agg-order" ast (format "~a over the enum column ~a (MySQL compares an enum aggregate by label, ORDER BY by index)" fn c)))]
             [_ (void)])))
       (term 'q-enum-agg-ok #t)))

(define-rule (check-query G recur) (list 'check-query scope ast schema params refined)
  ([_zd <- G (list 'no-zero-date-literal ast) 'q-zero-date-ok]
   [_is <- G (list 'no-int-slash ast) 'q-int-slash-ok]
   [_ol <- G (list 'no-offset-literal ast) 'q-offset-ok]
   [cols <- G (list 'schema-check ast schema params) 'q-cols]
   [_ot <- G (list 'order-total ast schema params) 'q-order-ok]
   [_fd <- G (list 'fd-group ast schema params) 'q-fd-group-ok]
   [_ea <- G (list 'enum-agg-order ast schema params) 'q-enum-agg-ok]
   [_nn <- G (list 'no-is-null-on-not-null ast schema params) 'q-null-test-ok]
   [_ce <- G (list 'coll-explicit ast schema params) 'q-coll-explicit-ok]
   [_os <- G (list 'opaque-store ast schema params) 'q-opaque-ok]
   [_ar <- G (list 'ascii-required ast schema params) 'q-ascii-ok]
   [_cf <- G (list 'coll-fixpoint-step ast schema params) 'q-coll-fixpoint-ok]
   [_lp <- G (list 'like-param-refined ast refined) 'q-like-param-ok]
   [_pii <- G (list 'no-pii-leak scope (term-value cols) ast schema) 'q-pii-ok]
   [_iso <- G (list 'context-isolation scope ast schema params) 'q-isolation-ok])
  => (term 'q-verified (term-value cols)))

(define q-rules (list check-query no-zero-date-literal no-int-slash no-offset-literal order-total fd-group enum-agg-order schema-check
                      no-is-null-on-not-null coll-explicit opaque-store ascii-required coll-fixpoint-step
                      like-param-refined no-pii-leak context-isolation))
(define derive-query (make-judgment q-rules))

(define (check-query-policy scope ast schema params #:refined [refined '()])
  (term-value (expect (derive-query #t (list 'check-query scope ast schema params refined) 32) 'q-verified)))

;; ---------------------------------------------------------------------------
;; DML judgments (G2-23′; G2-DESIGN §3.6 "1365, 1690 statically excluded", §6.2; Critic C14).
;; Statements are q-interp.rkt's q-dml forms over a dtable schema. Insert cells are literals, so
;; only an update's WHERE and assign values are expressions.
;; ---------------------------------------------------------------------------
(define (reject-dml rule stmt msg)
  (parameterize ([current-stage "dml-sequent"] [current-rule rule] [current-expr (~s stmt)])
    (raise-diagnostic msg)))

(define (dml-exprs stmt)
  (match stmt
    [(list* (app op-sym (or 'update 'update-dirty)) _ (list _ pred) (list* _ as) _)
     (cons pred (for/list ([a as]) (if (and (list? a) (= (length a) 2)) (cadr a) a)))]
    [_ '()]))

;; f on every compound expression node, outside (lit "...")
(define (walk-exprs f x)
  (match x
    [(list (app op-sym 'lit) _) (void)]
    [(? list?) (f x) (for ([y x]) (walk-exprs f y))]
    [_ (void)]))

;; Rule:No-Div-In-DML (QM-32). Division by zero in a DML expression is an evaluation error (MySQL
;; 1365 under ERROR_FOR_DIVISION_BY_ZERO, PG 22012) that no column CHECK models, so the class is
;; made unreachable: a division form (/ div mod %) in an update's WHERE or assign values is rejected.
(define (div-form? x) (and (pair? x) (memq (op-sym (car x)) '(/ div mod %)) #t))

(define-rule (no-div-in-dml G recur) (list 'no-div-in-dml stmt) ()
  => (begin
       (for ([e (dml-exprs stmt)])
         (walk-exprs (lambda (x)
                       (when (div-form? x)
                         (reject-dml "no-div-in-dml" stmt
                                     (format "division in a DML expression: ~s (MySQL 1365; DML has no division)" x))))
                     e))
       (term 'dml-div-ok #t)))

;; Rule:Unsigned-Arith-Proved (QM-33). MySQL raises 1690, an expression error and not a column
;; CHECK, when unsigned or BIGINT arithmetic leaves its range. PG computes add/sub exactly (q-render
;; casts every operand to numeric, as q-interp adds exactly), so it fails only at the assignment:
;; 22003 from the column's type, or 23514 from its __range CHECK. Each add/sub in an assign value whose target column, or any column under it, is
;; unsigned or 64-bit carries two obligations for every row the WHERE selects, when its value is
;; not NULL: it lies inside the target column's range, and inside its own MySQL arithmetic type
;; (BIGINT UNSIGNED [0, 2^64-1] when an operand is unsigned, else BIGINT; so an unsigned operand
;; going negative mid-expression is caught). Proved by Rosette/Z3 over one symbolic row: every
;; int column ranges over its type, and every nullable int column the WHERE or the node reads is
;; taken both NULL and non-NULL (each NULL pattern enumerated concretely). A WHERE that reads a
;; non-integer column is rejected, not proved (its cells are not modelled symbolically), and so is
;; a WHERE that selects no row of the domain (a proof under it would be vacuous). The evaluation
;; is q-interp's dml-eval and dml-where under Q-sym (one Q-IR semantics, QM-18).
(define (wide-int? t)
  (match t [(list 'int bits u?) (or u? (= bits 64))] [_ #f]))

(define (int-range-of t)
  (match t
    [(list 'int bits #t) (values 0 (sub1 (expt 2 bits)))]
    [(list 'int bits #f) (values (- (expt 2 (sub1 bits))) (sub1 (expt 2 (sub1 bits))))]))

(define (dml-col tb c)
  (and (string? c) (findf (lambda (x) (equal? (dcol-name x) c)) (dtable-cols tb))))

;; column names read by a DML expression or WHERE (bare strings or (col "c"), outside (lit ...))
(define (expr-cols tb e)
  (match e
    [(list (app op-sym 'lit) _) '()]
    [(list (app op-sym 'col) (? string? s)) (list s)]
    [(? string? s) (if (dml-col tb s) (list s) '())]
    [(? list?) (remove-duplicates (append-map (lambda (y) (expr-cols tb y)) e))]
    [_ '()]))

;; MySQL integer arithmetic is BIGINT, BIGINT UNSIGNED when an operand is unsigned
(define (arith-unsigned? tb e)
  (match e
    [(? string? c) (match (and (dml-col tb c) (dcol-type (dml-col tb c))) [(list 'int _ u?) u?] [_ #f])]
    [(list (app op-sym (or 'add 'sub)) a b) (or (arith-unsigned? tb a) (arith-unsigned? tb b))]
    [_ #f]))

(define max-null-cols 8)

(define (prove-in-range! stmt tb pred node target)
  (define (fail! fmt . args) (reject-dml "unsigned-arith-proved" stmt (apply format fmt args)))
  (unless (and (pair? target) (eq? (car target) 'int))
    (fail! "arithmetic ~s into a non-integer column" node))
  (define-values (lo hi) (int-range-of target))
  (define-values (alo ahi)
    (if (arith-unsigned? tb node) (values 0 (sub1 (expt 2 64))) (values (- (expt 2 63)) (sub1 (expt 2 63)))))
  (define wcols (expr-cols tb pred))
  (for ([c wcols])
    (unless (eq? (car (dcol-type (dml-col tb c))) 'int)
      (fail! "the WHERE reads non-integer column ~a; ~s is proved only under int-column WHEREs (MySQL 1690)" c node)))
  (define ncols
    (filter (lambda (c) (and (dcol-nullable? (dml-col tb c)) (eq? (car (dcol-type (dml-col tb c))) 'int)))
            (remove-duplicates (append wcols (expr-cols tb node)))))
  (when (> (length ncols) max-null-cols)
    (fail! "~s reads more than ~a nullable columns" node max-null-cols))
  (define D (make-Q-sym 0))
  (define selects?
    (for/fold ([any? #f]) ([nulls (in-combinations ncols)])
      (define-values (row dom)
        (for/lists (r d) ([c (dtable-cols tb)])
          (match (dcol-type c)
            [(list 'int _ _)
             #:when (not (member (dcol-name c) nulls))
             (define-symbolic* v integer?)
             (define-values (l h) (int-range-of (dcol-type c)))
             (values v (&& (<= l v) (<= v h)))]
            [_ (values 'null #t)])))
      (define sel
        (fresh-vc (solve (begin (assume (apply && dom)) (assert (dml-where D tb pred row))))))
      (cond
        [(sat? sel)
         (define result
           (fresh-vc
            (verify (begin (assume (apply && dom))
                           (assume (dml-where D tb pred row))
                           (let ([v (dml-eval tb node row)])
                             (unless (sql-null? v)
                               (assert (&& (<= lo v) (<= v hi) (<= alo v) (<= v ahi)))))))))
         (unless (unsat? result)
           (fail! "~s is not proved inside [~a, ~a] and its arithmetic type [~a, ~a] under the WHERE~a (MySQL 1690)"
                  node lo hi alo ahi (if (null? nulls) "" (format " with ~a NULL" nulls))))
         #t]
        [else any?])))
  (unless selects?
    (fail! "the WHERE selects no row of the column domains, so a proof of ~s would be vacuous" node)))

(define-rule (unsigned-arith-proved G recur) (list 'unsigned-arith-proved stmt schema) ()
  => (begin
       (match stmt
         [(list* (app op-sym (or 'update 'update-dirty)) t (list _ pred) (list* _ as) _)
          (define tb (findf (lambda (x) (equal? (dtable-name x) t)) schema))
          (unless tb (reject-dml "unsigned-arith-proved" stmt (format "unknown table ~s" t)))
          (define (col-type c) (let ([d (dml-col tb c)]) (and d (dcol-type d))))
          (for ([a as])
            (match-define (list c e) a)
            (define target (col-type c))
            (walk-exprs (lambda (x)
                          (match x
                            [(list (app op-sym (or 'add 'sub)) _ _)
                             (when (or (wide-int? target) (ormap (lambda (y) (wide-int? (col-type y))) (expr-cols tb x)))
                               (prove-in-range! stmt tb pred x target))]
                            [_ (void)]))
                        e))]
         [_ (void)])
       (term 'dml-arith-ok #t)))

(define-rule (check-dml G recur) (list 'check-dml stmt schema)
  ([_d <- G (list 'no-div-in-dml stmt) 'dml-div-ok]
   [_a <- G (list 'unsigned-arith-proved stmt schema) 'dml-arith-ok])
  => (term 'dml-verified #t))

(define derive-dml (make-judgment (list check-dml no-div-in-dml unsigned-arith-proved)))

(define (check-dml-policy stmt schema)
  (term-value (expect (derive-dml #t (list 'check-dml stmt schema) 8) 'dml-verified)))

(module+ test
  (require rackunit racket/runtime-path json (only-in "q-interp.rkt" dtable dcol q-dml qdom-key= qdom-contains) (only-in "q-dom.rkt" run-q-conc))
  (define-runtime-path schema-path "../specs/q-schema.json")
  (define s (load-q-schema schema-path))
  (define tparams '(("tenant_id" "int")))

  ;; 1. Properly tenant-isolated query passes
  (define q-safe
    '(project ("id" "balance")
       (filter (and (= "tenant_id" (param "tenant_id" "int")) (= "frozen" 0))
               (scan "accounts"))))
  (check-not-exn (lambda () (check-query-policy "tenant" q-safe s tparams)))

  ;; 2. Missing tenant predicate is caught by Rule:Tenant-Isolation with concrete cross-tenant rows
  (define q-leak
    '(project ("id" "balance")
       (filter (= "frozen" 0) (scan "accounts"))))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "query-sequent")
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")
          (member "accounts" (hash-ref (hash-ref (exn:diagnostic-payload e) 'model) 'leaking_tables))))
   (lambda () (check-query-policy "tenant" q-leak s tparams)))

  ;; 3. Cross-tenant join leak (accounts filtered, transfers NOT tenant-matched) is caught
  (define q-join-leak
    '(project ("id" "amount")
       (join (filter (= "tenant_id" (param "tenant_id" "int")) (scan "accounts"))
             (scan "transfers")
             (= (col "l" "id") (col "r" "from_acct")))))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "query-sequent")
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")
          (member "transfers" (hash-ref (hash-ref (exn:diagnostic-payload e) 'model) 'leaking_tables))))
   (lambda () (check-query-policy "tenant" q-join-leak s tparams)))

  ;; 4. OR-bypass leak is caught by semantic non-interference
  (define q-or-leak
    '(project ("id" "balance")
       (filter (or (= "tenant_id" (param "tenant_id" "int")) (= "frozen" 0))
               (scan "accounts"))))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")))
   (lambda () (check-query-policy "tenant" q-or-leak s tparams)))

  ;; 5. Aggregate group-sum missing tenant filter is caught
  (define q-agg-leak
    '(group-sum ("frozen") "balance" "total_balance" (scan "accounts")))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")))
   (lambda () (check-query-policy "tenant" q-agg-leak s tparams)))

  ;; 6. Rule:No-PII-Leak rejects projecting owner_email (even renamed) in public/analytics scope
  (define q-pii-public
    '(project ("id" (as "owner_email" "contact")) (scan "accounts")))
  (for ([sc '("public" "analytics")])
    (check-exn
     (lambda (e)
       (and (exn:diagnostic? e)
            (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "query-sequent")
            (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "no-pii-leak")))
     (lambda () (check-query-policy sc q-pii-public s '()))))

  ;; 7. Non-PII analytics query passes
  (define q-analytics-ok
    '(group-sum ("tenant_id") "balance" "total_balance" (scan "accounts")))
  (check-not-exn (lambda () (check-query-policy "analytics" q-analytics-ok s '())))

  ;; 8. Tenant-scoped query projecting PII with tenant isolation passes
  (define q-tenant-pii
    '(project ("id" "owner_email")
       (filter (= "tenant_id" (param "tenant_id" "int")) (scan "accounts"))))
  (check-not-exn (lambda () (check-query-policy "tenant" q-tenant-pii s tparams)))

  ;; 9. G2-27: the key is the declared context, not a literal. A project scope keyed by a
  ;; differently named param and per-table key columns (`pid`, `id`); fg_config tables apart.
  (define ps
    (parse-q-schema
     (hasheq 'context (hasheq 'project (hasheq 'param "req_project" 'type "int" 'tag "project-key")
                              'actor (hasheq 'param "req_user" 'type "int"))
             'tables (list (hasheq 'name "item" 'columns
                                   (list (hasheq 'name "id" 'type "int" 'primary_key #t)
                                         (hasheq 'name "pid" 'type "int" 'tags '("project-key"))
                                         (hasheq 'name "state" 'type "int")))
                           (hasheq 'name "proj" 'columns
                                   (list (hasheq 'name "id" 'type "int" 'tags '("project-key"))))
                           (hasheq 'name "client" 'database "fg_config" 'columns
                                   (list (hasheq 'name "id" 'type "int")))))))
  (define pp '(("req_project" "int")))
  (define (diag-rule thunk)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))]) (thunk) #f))
  (check-not-exn
   (lambda () (check-query-policy "project" '(filter (and (= "pid" (param "req_project" "int")) (= "state" 0))
                                                     (scan "item")) ps pp)))
  (check-not-exn
   (lambda () (check-query-policy "project" '(filter (= "id" (param "req_project" "int")) (scan "proj")) ps pp)))
  (check-equal? (diag-rule (lambda () (check-query-policy "project" '(filter (= "state" 0) (scan "item")) ps pp)))
                "project-isolation")
  ;; the tenant context does not exist in this schema, and an untagged entry is not a scope
  (check-equal? (diag-rule (lambda () (check-query-policy "tenant" '(scan "item") ps '()))) "scope")
  (check-equal? (diag-rule (lambda () (check-query-policy "actor" '(scan "item") ps '(("req_user" "int"))))) "scope")
  (check-equal? (diag-rule (lambda () (check-query-policy "admin"
                                                          '(join (scan "item") (scan "client") (= (col "l" "id") (col "r" "id")))
                                                          ps '())))
                "single-database")

  ;; G2-20 static bans over the NULL corpus schema (checks/qnull/schema.json:
  ;; items.owner/score/label nullable; items.id, tags.id NOT NULL). rule-of gives
  ;; the rule of the diagnostic a query raises, or 'pass.
  (define-runtime-path qnull-path "../checks/qnull/schema.json")
  (define ns (load-q-schema qnull-path))
  (define (rule-of scope q)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
      (check-query-policy scope q ns tparams)
      'pass))
  (define ti '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "items")))
  (define tt '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "tags")))
  (define (lj on) `(left-join ,ti ,tt ,on))
  (define on-ok '(= (col "r" "item_id") (col "l" "id")))

  ;; 10. QM-28: the ban reads DERIVED nullability. Pass twin: the anti-join tests
  ;;    tags.id (NOT NULL in its table) after the left-join NULL-extends it.
  (test-case "QM-28 anti-join is-null on a NULL-extended column is accepted"
    (check-equal? (rule-of "tenant" `(project ("id") (filter (is-null "r_id") ,(lj on-ok)))) 'pass)
    (check-equal? (rule-of "tenant" `(project ("id") (filter (not-null "tag") ,(lj on-ok)))) 'pass))
  (test-case "QM-28 is-null on a NOT NULL column is rejected (preserved side, base scan, ON)"
    (check-equal? (rule-of "tenant" `(project ("id") (filter (is-null "id") ,(lj on-ok)))) "no-is-null-on-not-null")
    (check-equal? (rule-of "admin" '(filter (is-null "id") (scan "items"))) "no-is-null-on-not-null")
    (check-equal? (rule-of "admin" '(filter (not-null "tenant_id") (scan "tags"))) "no-is-null-on-not-null")
    (check-equal? (rule-of "tenant" `(project ("id") ,(lj `(and ,on-ok (is-null (col "r" "id")))))) "no-is-null-on-not-null"))
  (test-case "is-null on a non-column operand is a named rejection"
    (check-equal? (rule-of "admin" '(filter (is-null (= "owner" 1)) (scan "items"))) "no-is-null-on-not-null"))
  (test-case "QM-28 is-null on a nullable base column is accepted"
    (check-equal? (rule-of "admin" '(filter (is-null "owner") (scan "items"))) 'pass)
    (check-equal? (rule-of "admin" '(filter (or (not-null "label") (is-null "score")) (scan "items"))) 'pass))

  ;; 10b. A pii tag that a rotating fixpoint step carries into column "a" after 3
  ;;     rounds is seen by no-pii-leak (fixpoint typing iterates to convergence).
  (define rps (parse-q-schema
              (hasheq 'tables (list (hasheq 'name "p" 'columns
                                            (list (hasheq 'name "a" 'type "text") (hasheq 'name "b" 'type "text")
                                                  (hasheq 'name "c" 'type "text") (hasheq 'name "d" 'type "text" 'tags '("pii"))))))))
  (define (rot-pii out)
    `(project (,out) (fixpoint "rec" (project ("a" "b" "c" "d") (scan "p"))
                               (project ("b" "c" "d" "a") (scan "rec")))))
  (test-case "pii rotated into column a by a fixpoint step is rejected by no-pii-leak"
    (check-exn (lambda (e) (and (exn:diagnostic? e) (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "no-pii-leak")))
               (lambda () (check-query-policy "public" (rot-pii "a") rps '()))))

  ;; 11. QM-27: a zero-date literal (zero year, month or day; a datetime too) is
  ;;     rejected by no-zero-date-literal, before typing would call it an unknown
  ;;     column. Twin: a valid date literal is not this rule's (typing rejects it).
  (test-case "QM-27 zero-date literal rejected by no-zero-date-literal"
    (for ([d '("0000-00-00" "2024-00-10" "2024-05-00" "0000-00-00 00:00:00")])
      (check-equal? (rule-of "admin" `(filter (= "label" ,d) (scan "items"))) "no-zero-date-literal" d)))
  (test-case "QM-27 twin: a valid date literal is not a zero date"
    (check-equal? (rule-of "admin" '(filter (= "label" "2024-05-01") (scan "items"))) "schema-check"))

  ;; 12. QM-29: an integer `/` anywhere in a query (a predicate, a nested relation) is rejected
  ;;     by no-int-slash, before typing would call `/` an unknown operator.
  (test-case "QM-29 integer slash rejected by no-int-slash"
    (check-equal? (rule-of "admin" '(filter (= (/ "score" 2) 1) (scan "items"))) "no-int-slash")
    (check-equal? (rule-of "admin" '(project ("id") (filter (> "/" 1) (filter (= ("/" "owner" 3) 0) (scan "items")))))
                  "no-int-slash"))
  (test-case "QM-29 twin: a query with no `/` form is not this rule's"
    (check-equal? (rule-of "admin" '(filter (= "score" 2) (scan "items"))) 'pass))

  ;; 13. G2-23′ DML judgments over a dtable schema (q-interp.rkt): qty int unsigned, big bigint.
  (define dsch
    (list (dtable "item" (list (dcol "id" '(int 32 #f) #f #f) (dcol "qty" '(int 32 #t) #f #f)
                               (dcol "level" '(int 8 #f) #t #f) (dcol "big" '(int 64 #f) #t #f)
                               (dcol "name" '(text "varchar" 5) #t "utf8mb4"))
                  '("id") '() '() '())))
  (define (dml-rule-of stmt)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
      (check-dml-policy stmt dsch)
      'pass))
  ;; QM-32: a division form in an update's assign value or WHERE is rejected by no-div-in-dml
  ;; (not by no-int-slash, which judges queries; `div` and `mod` are no query rule's).
  (test-case "QM-32 division in a DML expression rejected by no-div-in-dml"
    (check-equal? (dml-rule-of '(update "item" (where (= "id" 1)) (assign ("level" (div "level" 2))))) "no-div-in-dml")
    (check-equal? (dml-rule-of '(update-dirty "item" (where (= "id" 1)) (assign ("level" (div "level" 2))) (touch ("big" 1)))) "no-div-in-dml")
    (check-equal? (dml-rule-of '(update "item" (where (= (mod "id" 2) 0)) (assign ("level" 1)))) "no-div-in-dml")
    (check-equal? (dml-rule-of '(update "item" (where (= "id" 1)) (assign ("qty" (/ "qty" 2))))) "no-div-in-dml"))
  (test-case "QM-32 twin: a DML statement with no division is not this rule's"
    (check-equal? (dml-rule-of '(update "item" (where (= "id" 1)) (assign ("level" (add "level" 1))))) 'pass)
    (check-equal? (dml-rule-of '(insert "item" ("id" "qty") (("1" "div")))) 'pass))
  ;; QM-33: unsigned or BIGINT arithmetic the WHERE does not bound is rejected.
  (test-case "QM-33 unproved unsigned or BIGINT arithmetic rejected by unsigned-arith-proved"
    (check-equal? (dml-rule-of '(update "item" (where (= "id" 1)) (assign ("qty" (sub "qty" 1))))) "unsigned-arith-proved")
    (check-equal? (dml-rule-of '(update-dirty "item" (where (= "id" 1)) (assign ("qty" (sub "qty" 1))))) "unsigned-arith-proved")
    (check-equal? (dml-rule-of '(update "item" (where (= "id" 1)) (assign ("big" (add "big" 1))))) "unsigned-arith-proved")
    (check-equal? (dml-rule-of '(update "item" (where (< "qty" 10)) (assign ("level" (add "qty" 200))))) "unsigned-arith-proved")
    ;; review of 795a4d4: a WHERE on NULL-ness or on a non-int column made the proof vacuous
    (check-equal? (dml-rule-of '(update "item" (where (is-null "level")) (assign ("qty" (sub "qty" 1))))) "unsigned-arith-proved")
    (check-equal? (dml-rule-of '(update "item" (where (is-null "big")) (assign ("qty" (sub "qty" 1))))) "unsigned-arith-proved")
    (check-equal? (dml-rule-of '(update "item" (where (not (is-null "name"))) (assign ("qty" (sub "qty" 1))))) "unsigned-arith-proved")
    (check-equal? (dml-rule-of '(update "item" (where (= "name" "name")) (assign ("qty" (sub "qty" 1))))) "unsigned-arith-proved")
    ;; the unsigned intermediate qty - 5 goes negative for qty < 5 although level holds it
    (check-equal? (dml-rule-of '(update "item" (where (< "qty" 10)) (assign ("level" (sub "qty" 5))))) "unsigned-arith-proved")
    (check-equal? (dml-rule-of '(update "item" (where (and (>= "qty" 1) (< "qty" 10))) (assign ("level" (add (sub "qty" 5) 5))))) "unsigned-arith-proved")
    ;; a WHERE no row satisfies proves nothing
    (check-equal? (dml-rule-of '(update "item" (where (< "qty" 0)) (assign ("qty" (sub "qty" 1))))) "unsigned-arith-proved"))
  (test-case "QM-33 twin: arithmetic the WHERE bounds is accepted"
    (check-equal? (dml-rule-of '(update "item" (where (>= "qty" 1)) (assign ("qty" (sub "qty" 1))))) 'pass)
    (check-equal? (dml-rule-of '(update "item" (where (and (= "id" 1) (< "qty" 100))) (assign ("qty" (add "qty" 1))))) 'pass)
    (check-equal? (dml-rule-of '(update "item" (where (< "big" 0)) (assign ("big" (add "big" 1))))) 'pass)
    (check-equal? (dml-rule-of '(update "item" (where (< "qty" 10)) (assign ("level" (add "qty" 100))))) 'pass)
    (check-equal? (dml-rule-of '(update "item" (where (and (>= "qty" 5) (< "qty" 10))) (assign ("level" (sub "qty" 5))))) 'pass)
    (check-equal? (dml-rule-of '(update "item" (where (and (not (is-null "level")) (>= "qty" 1))) (assign ("qty" (sub "qty" 1))))) 'pass)
    (check-equal? (dml-rule-of '(update "item" (where (and (is-null "big") (>= "qty" 1))) (assign ("qty" (sub "qty" 1))))) 'pass)
    (check-equal? (dml-rule-of '(update "item" (where (= "id" 1)) (assign ("name" (lit "a"))))) 'pass))
  ;; q-dml refuses a schema whose primary-key column is nullable (PG would give 23502 on NULL)
  (test-case "q-dml refuses a nullable primary-key column"
    (define nsch (list (dtable "t" (list (dcol "k" '(int 32 #f) #t #f)) '("k") '() '() '())))
    (check-exn exn:fail:user? (lambda () (q-dml (make-Q-sym 0) nsch (hash) '(insert "t" ("k") ((null)))))))

  ;; 14. G2-22b′ collation judgments over the collation corpus schema (checks/qcoll/schema.json):
  ;;     people.name/nick utf8mb3_general_ci, code utf8mb3_bin, email unicode_ci [ascii],
  ;;     note unicode_ci [opaque_store]; words.word plain (exact) text.
  (define-runtime-path qcoll-path "../checks/qcoll/schema.json")
  (define cs (load-q-schema qcoll-path))
  (define (crule q [sch cs])
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
      (check-query-policy "admin" q sch '(("p" "text")))
      'pass))
  (define wp '(join (scan "words") (scan "people") (= (col "l" "word") (col "r" "name"))))
  (test-case "QM-11p two collations in one comparison without collate are rejected by coll-explicit"
    (check-equal? (crule '(filter (= "name" "code") (scan "people"))) "coll-explicit")
    (check-equal? (crule wp) "coll-explicit")
    (check-equal? (crule '(filter (in "code" ((param "p" "text"))) (filter (not (= "nick" "code")) (scan "people")))) "coll-explicit")
    (check-equal? (crule '(filter (= (collate "name" "utf8mb3_bin") (collate "code" "utf8mb3_general_ci")) (scan "people")))
                  "coll-explicit"))
  (test-case "QM-11p twin: one collation, or one explicit collate, is accepted"
    (check-equal? (crule '(filter (= "name" (param "p" "text")) (scan "people"))) 'pass)
    (check-equal? (crule '(filter (= "name" "nick") (scan "people"))) 'pass)
    (check-equal? (crule '(filter (= (collate "name" "utf8mb3_bin") "code") (scan "people"))) 'pass)
    (check-equal? (crule '(join (scan "words") (scan "people") (= (collate (col "l" "word") "utf8mb3_general_ci") (col "r" "name"))))
                  'pass))
  (test-case "QM-30 an opaque_store column compared or deduped is rejected by opaque-store"
    (check-equal? (crule '(filter (= "note" (param "p" "text")) (scan "people"))) "opaque-store")
    (check-equal? (crule '(filter (= (collate "note" "utf8mb4_unicode_ci") "email") (scan "people"))) "opaque-store")
    (check-equal? (crule '(project ("id") (filter (= (collate (collate "note" "utf8mb4_bin") "utf8mb4_bin") (param "p" "text"))
                                                  (scan "people"))))
                  "opaque-store")
    (check-equal? (crule '(distinct (project ("id" "note") (scan "people")))) "opaque-store")
    (check-equal? (crule '(group-sum ("note") "score" "s" (scan "people"))) "opaque-store"))
  (test-case "QM-30 twin: an opaque_store column stored, projected or NULL-tested is accepted"
    (check-equal? (crule '(project ("id" "note") (filter (= "email" (param "p" "text")) (scan "people")))) 'pass)
    (check-equal? (crule '(filter (is-null "note") (scan "people"))) 'pass))
  (define us (parse-q-schema
              (hasheq 'tables (list (hasheq 'name "u" 'columns
                                            (list (hasheq 'name "id" 'type "int" 'primary_key #t)
                                                  (hasheq 'name "x" 'type "text" 'collation "utf8mb4_unicode_ci")
                                                  (hasheq 'name "y" 'type "text" 'collation "utf8mb4_0900_ai_ci" 'domains '("ascii_alnum"))
                                                  (hasheq 'name "z" 'type "text" 'collation "utf8mb3_general_ci")))))))
  (test-case "QM-31 a column compared or deduped under an ascii collation without the ascii domain is rejected"
    (check-equal? (crule '(filter (= "x" (param "p" "text")) (scan "u")) us) "ascii-required")
    (check-equal? (crule '(distinct (project ("x") (scan "u"))) us) "ascii-required")
    (check-equal? (crule '(filter (= (collate "z" "utf8mb4_unicode_ci") (param "p" "text")) (scan "u")) us) "ascii-required")
    (check-equal? (crule '(filter (= (collate "name" "utf8mb4_unicode_ci") "email") (scan "people"))) "ascii-required")
    (check-equal? (crule '(filter (= (collate (collate "name" "utf8mb3_general_ci") "utf8mb4_unicode_ci") (param "p" "text"))
                                  (scan "people")))
                  "ascii-required"))
  (test-case "QM-31 twin: ascii or ascii_alnum columns under an ascii collation are accepted"
    (check-equal? (crule '(distinct (project ("y") (scan "u"))) us) 'pass)
    (check-equal? (crule '(filter (= (collate "y" "utf8mb4_unicode_ci") (param "p" "text")) (scan "u")) us) 'pass)
    (check-equal? (crule '(filter (= "email" (param "p" "text")) (scan "people"))) 'pass)
    (check-equal? (crule '(project ("x") (scan "u")) us) 'pass))
  ;; G2-22b′ key-class representative: inside a fixpoint step a collated column is compared under its
  ;; own collation only (the must-reject case of checks/qcoll; its accepted twins are corpus cases)
  (define (reach-step on) `(fixpoint "reach" (project ("src" "dst") (scan "edges"))
                                     (project ("src" "r_dst") (join (scan "reach") (project ("src" "dst") (scan "edges")) ,on))))
  (test-case "a collated column compared under another collation inside a fixpoint step is rejected by coll-fixpoint-step"
    (check-equal? (crule (reach-step '(= (collate (col "l" "dst") "utf8mb3_bin") (col "r" "src")))) "coll-fixpoint-step")
    (check-equal? (crule `(filter (= "src" (param "p" "text"))
                                  (fixpoint "reach" (project ("src" "dst") (scan "edges"))
                                            (filter (= (collate "src" "utf8mb4_bin") (param "p" "text")) (scan "reach")))))
                  "coll-fixpoint-step"))
  ;; CP-4 (round-2 review): the comparison's collation is set by a collate on ANY operand (q-interp
  ;; compare-type), so a collate on a parameter or on a plain-text column views the plain collated
  ;; column under it; the must_reject entries of checks/qcoll/corpus.json are the reviewers' queries
  ;; and seeds, where Q-conc and the rendered SQL differ.
  (define-runtime-path qcoll-corpus-path "../checks/qcoll/corpus.json")
  (define pbin '(collate (param "p" "text") "utf8mb3_bin"))
  (define reach-base '(project ("src" "dst") (scan "edges")))
  (test-case "CP-4 a collate on a parameter or a plain-text column that sets another collation for a collated column in a fixpoint step is rejected by coll-fixpoint-step"
    (check-equal? (crule `(fixpoint "reach" ,reach-base (project ("dst" "src") (filter (= "src" ,pbin) (scan "reach")))))
                  "coll-fixpoint-step")
    (check-equal? (crule `(fixpoint "reach" ,reach-base (project ("dst" "src") (filter (= ,pbin "src") (scan "reach")))))
                  "coll-fixpoint-step")
    ;; the `in` variant: q-core types an `in` member as a literal, parameter or NULL of the tested
    ;; value's type, so a collate member is a type error (schema-check) before this rule; a collate on
    ;; the tested column is this rule's
    (check-equal? (crule `(fixpoint "reach" ,reach-base (filter (in "dst" (,pbin)) (scan "reach")))) "schema-check")
    (check-equal? (crule `(fixpoint "reach" ,reach-base (filter (in (collate "dst" "utf8mb3_bin") ((param "p" "text"))) (scan "reach"))))
                  "coll-fixpoint-step")
    (check-equal? (crule (reach-step '(= (col "l" "dst") (collate (col "r" "src") "utf8mb3_bin")))) "coll-fixpoint-step")
    (check-equal? (crule `(fixpoint "reach" ,reach-base
                                    (project ("src" "dst") (join (scan "reach") (scan "words")
                                                                 (= (col "l" "dst") (collate (col "r" "word") "utf8mb3_bin"))))))
                  "coll-fixpoint-step")
    (check-equal? (crule (reach-step '(= (col "l" "dst") (collate (collate (col "r" "src") "utf8mb3_general_ci") "utf8mb3_bin"))))
                  "coll-fixpoint-step"))
  (test-case "CP-4 the must_reject entries of checks/qcoll/corpus.json are rejected by coll-fixpoint-step, and Q-conc differs from the rendered SQL on their seeds"
    (define corpus (call-with-input-file qcoll-corpus-path read-json))
    (check-equal? (length (hash-ref corpus 'must_reject)) 4)
    (for ([m (hash-ref corpus 'must_reject)])
      (define ps (hash-ref m 'params))
      (check-equal? (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
                      (check-query-policy "admin" (hash-ref m 'spec) cs (for/list ([p ps]) (list (car p) (cadr p))))
                      'pass)
                    (hash-ref m 'rule) (hash-ref m 'name))
      (define seed (for/hash ([(t rows) (in-hash (hash-ref m 'seed))]) (values (symbol->string t) rows)))
      (define (bag rows) (sort (map ~s rows) string<?))
      (define got (run-q-conc (hash-ref m 'spec) seed cs (for/hash ([p ps]) (values (car p) (caddr p)))))
      (check-equal? (bag got) (bag (hash-ref m 'q_conc)) (hash-ref m 'name))
      (check-not-equal? (bag got) (bag (hash-ref m 'pg)) (hash-ref m 'name))))
  ;; CP-5 (round-3 review): a collate of a collate compares the innermost column under the OUTER
  ;; collation (q-interp compare-type, q-render key-operand), so every judgment over coll-uses must
  ;; see that column through any depth of collates
  (define (nest e cs) (for/fold ([e e]) ([c cs]) `(collate ,e ,c)))
  (test-case "CP-5 a column under nested collates is checked by coll-fixpoint-step, opaque-store and ascii-required"
    (check-equal? (crule `(fixpoint "reach" ,reach-base
                                    (project ("dst" "src")
                                             (filter (= ,(nest "src" '("utf8mb3_general_ci" "utf8mb3_bin")) (param "p" "text"))
                                                     (scan "reach")))))
                  "coll-fixpoint-step")
    (check-equal? (crule `(fixpoint "reach" ,reach-base
                                    (project ("dst" "src")
                                             (filter (= ,(nest "src" '("utf8mb3_bin" "utf8mb3_general_ci" "utf8mb3_bin")) (param "p" "text"))
                                                     (scan "reach")))))
                  "coll-fixpoint-step")
    (check-equal? (crule `(project ("id") (filter (= ,(nest "note" '("utf8mb3_bin" "utf8mb3_bin")) (param "p" "text")) (scan "people"))))
                  "opaque-store")
    (check-equal? (crule `(project ("id") (filter (= ,(nest "note" '("utf8mb4_bin" "utf8mb4_bin" "utf8mb4_bin")) (param "p" "text"))
                                                  (scan "people"))))
                  "opaque-store")
    (check-equal? (crule `(filter (= ,(nest "label" '("latin1_swedish_ci" "utf8mb4_unicode_ci")) (param "p" "text")) (scan "people")))
                  "ascii-required")
    (check-equal? (crule `(filter (= ,(nest "x" '("utf8mb3_general_ci" "utf8mb3_bin" "utf8mb4_0900_ai_ci")) (param "p" "text")) (scan "u")) us)
                  "ascii-required"))
  (test-case "CP-5 twin: a nested collate at the column's own collation in a step, or an ascii column, is accepted"
    (check-equal? (crule `(fixpoint "reach" ,reach-base
                                    (project ("dst" "src")
                                             (filter (= ,(nest "src" '("utf8mb3_bin" "utf8mb3_general_ci")) (param "p" "text"))
                                                     (scan "reach")))))
                  'pass)
    (check-equal? (crule `(filter (= ,(nest "email" '("utf8mb3_bin" "utf8mb4_unicode_ci")) (param "p" "text")) (scan "people")))
                  'pass))
  (test-case "coll-fixpoint-step twin: own collation in a step, or another collation outside any step, is accepted"
    (check-equal? (crule `(fixpoint "reach" ,reach-base
                                    (project ("dst" "src") (filter (= "src" (collate (param "p" "text") "utf8mb3_general_ci"))
                                                                   (scan "reach")))))
                  'pass)
    (check-equal? (crule `(fixpoint "reach" ,reach-base
                                    (project ("src" "dst") (join (scan "reach") (scan "words")
                                                                 (= (col "l" "dst") (collate (col "r" "word") "utf8mb3_general_ci"))))))
                  'pass)
    (check-equal? (crule `(project ("id") (filter (= "src" ,pbin) (scan "edges")))) 'pass)
    (check-equal? (crule (reach-step '(= (col "l" "dst") (col "r" "src")))) 'pass)
    (check-equal? (crule (reach-step '(= (collate (col "l" "dst") "utf8mb3_general_ci") (col "r" "src")))) 'pass)
    (check-equal? (crule '(filter (= (collate "name" "utf8mb3_bin") (param "p" "text"))
                                  (group-sum ("name") "score" "total" (scan "people"))))
                  'pass))

  ;; 15. G2-26′ restricted contains (G2-DESIGN §3.8): the like-param-refined judgment (QM-34) and the
  ;;     no-pad, no-key-congruence meaning of contains_c in both domains (QM-16).
  (define refd '(("p" "text") ("code" "text")))
  (define (lrule q [refined '("code")])
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
      (check-query-policy "admin" q cs refd #:refined refined)
      'pass))
  (define (has-code pat) `(project ("id") (filter (contains "name" ,pat) (scan "issues"))))
  (test-case "QM-34 contains with an unrefined pattern parameter is rejected by like-param-refined"
    (check-equal? (lrule (has-code '(param "p" "text"))) "like-param-refined")
    (check-equal? (lrule (has-code '(param "code" "text")) '()) "like-param-refined")
    (check-equal? (lrule `(filter (not (contains "name" (param "p" "text"))) (scan "issues"))) "like-param-refined"))
  (test-case "QM-34 twin: contains with an LR-09-refined pattern parameter is accepted"
    (check-equal? (lrule (has-code '(param "code" "text"))) 'pass)
    (check-equal? (params-refined (list (hasheq 'name "code" 'type "text" 'refine "like-param-refined")
                                        (hasheq 'name "p" 'type "text") '("q" "text")))
                  '("code")))
  (test-case "contains on an opaque_store column, or on plain text, is rejected"
    (check-equal? (lrule '(filter (contains "note" (param "code" "text")) (scan "people"))) "opaque-store")
    (check-equal? (lrule '(filter (contains "word" (param "code" "text")) (scan "words"))) "schema-check"))
  (test-case "QM-16 contains does not pad and has no key_c congruence (the 'abc '/'c ' counterexample)"
    ;; Q-conc: LIKE never pads, so 'abc ' contains 'c ' and 'abc' does not, though key_c('abc') = key_c('abc ')
    (define idb (hash "issues" '((1 10 "abc" 1) (2 10 "abc " 2) (3 10 null 3))))
    (define (ids q pat) (run-q-conc q idb cs (hash "code" pat)))
    (check-equal? (ids (has-code '(param "code" "text")) "c ") '((2)))
    (check-equal? (ids (has-code '(param "code" "text")) "C") '((1) (2)))
    ;; (contains(NULL, p) = U is q-dom's unit 6 and the PG corpus's not_contains_name: this unit stays
    ;; a QM-16 catcher that the 3VL mutants QM-01/QM-02 do not touch)
    ;; Q-sym: equal keys do not force equal contains (no key congruence)
    (define D (make-Q-sym 1))
    (define-symbolic a b pt integer?)
    (define ty 'text:utf8mb3_general_ci)
    (check-true (sat? (solve (begin (assert ((qdom-key= D) a b ty))
                                    (assert ((qdom-contains D) a pt ty))
                                    (assert (! ((qdom-contains D) b pt ty)))))))
    ;; ... while function congruence on the raw arguments holds
    (check-false (sat? (solve (begin (assert (= a b))
                                     (assert ((qdom-contains D) a pt ty))
                                     (assert (! ((qdom-contains D) b pt ty))))))))
  (test-case "QM-16b the boundary-straddling row: weights 4100 4100 do not contain 0041"
    (check-equal? (run-q-conc (has-code '(param "code" "text")) (hash "issues" '((1 10 "\u4100\u4100" 1))) cs (hash "code" "A"))
                  '())))

(module+ test
  ;; G2-24′ order judgments over the pagination corpus schemas (checks/qpage: pages.created nullable,
  ;; pages.id the primary key; pg-schema.json: an enum, a no_ctl collated handle).
  (require rackunit racket/runtime-path json)
  (define-runtime-path qpage-schema "../checks/qpage/schema.json")
  (define-runtime-path qpage-corpus "../checks/qpage/corpus.json")
  (define-runtime-path qpage-pg-schema "../checks/qpage/pg-schema.json")
  (define-runtime-path qpage-pg-corpus "../checks/qpage/pg-corpus.json")
  (define gs (load-q-schema qpage-schema))
  (define gps (load-q-schema qpage-pg-schema))
  (define (grule q ps [sch gs])
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
      (check-query-policy "tenant" q sch ps)
      'pass))
  (define T '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "pages")))
  (define TP '(("tenant_id" "int")))
  (define KP '(("tenant_id" "int") ("c" "int") ("i" "int") ("lim" "int")))
  (define (ks order side [rel T]) `(keyset ,order (,side (param "c" "int") (param "i" "int")) (param "lim" "int") 1 ,rel))
  (test-case "QM-13 a nullable keyset key without nulls_low / nulls_high is rejected by keyset-total"
    (check-equal? (grule (ks '(("created" "desc") ("id" "desc")) 'after) KP) "keyset-total"))
  (test-case "QM-13 twin: with nulls_low it is accepted (its keyset lemma proved); a nullable key that does not lead is not"
    (check-equal? (grule (ks '(("created" "desc" "nulls_low") ("id" "desc")) 'after) KP) 'pass)
    (check-equal? (grule (ks '(("created" "asc" "nulls_high") ("id" "asc")) 'before) KP) 'pass)
    (check-equal? (grule `(keyset (("rnk" "asc") ("created" "asc" "nulls_low") ("id" "asc"))
                                  (after (param "c" "int") (param "x" "int") (param "i" "int")) 5 0 ,T)
                         (append KP '(("x" "int"))))
                  "keyset-total"))
  (test-case "QM-23 limit over an order with no derived NOT NULL unique key is rejected by limit-needs-total-order"
    (check-equal? (grule `(limit 5 (order-by (("rnk" "asc") ("created" "asc")) ,T)) TP) "limit-needs-total-order")
    (check-equal? (grule `(limit 5 (order-by (("rnk" "asc") ("name" "asc")) (project ("rnk" "name") ,T))) TP)
                  "limit-needs-total-order")
    ;; a join keeps only the pairs of both sides' keys (a link table's key must be added)
    (check-equal? (grule `(limit 5 (order-by (("id" "asc")) (join ,T ,T (= (col "l" "id") (col "r" "id"))))) TP)
                  "limit-needs-total-order"))
  (test-case "QM-23 twin: a key list holding the derived key (renamed through project, or both join keys) is accepted"
    (check-equal? (grule `(limit 5 (order-by (("rnk" "asc") ("id" "asc")) ,T)) TP) 'pass)
    (check-equal? (grule `(limit 5 (order-by (("rnk" "asc") ("ident" "asc")) (project ("rnk" (as "id" "ident")) ,T))) TP) 'pass)
    (check-equal? (grule `(limit 5 (order-by (("id" "asc") ("r_id" "desc")) (join ,T ,T (= (col "l" "id") (col "r" "id"))))) TP)
                  'pass))
  (test-case "QM-23 QM-13 the must_reject entries of checks/qpage are rejected by their named rules"
    (for ([f (list qpage-corpus qpage-pg-corpus)] [sch (list gs gps)])
      (define ms (hash-ref (call-with-input-file f read-json) 'must_reject))
      (check-true (pair? ms))
      (for ([m ms])
        (check-equal? (grule (hash-ref m 'spec) (for/list ([p (hash-ref m 'params)]) (list (car p) (cadr p))) sch)
                      (hash-ref m 'rule) (hash-ref m 'name)))))
  (test-case "QM-26 a datetime literal with a UTC offset is rejected by no-offset-literal"
    (for ([d '("2024-05-01 10:00:00+05:00" "2024-05-01T10:00:00Z" "2024-05-01T10:00-0300" "2024-05-01 10:00:00.5+00")])
      (check-equal? (grule `(filter (= "name" ,d) ,T) TP) "no-offset-literal" d)))
  (test-case "QM-26 twin: a datetime literal without an offset is not this rule's"
    (check-equal? (grule `(filter (= "name" "2024-05-01 10:00:00") ,T) TP) "schema-check"))
  (test-case "order-total: top only, total even without limit, key types and domains"
    (check-equal? (grule `(project ("id") (order-by (("id" "asc")) ,T)) TP) "order-top")
    (check-equal? (grule `(order-by (("rnk" "asc")) ,T) TP) "order-total")
    (check-equal? (grule `(order-by (("name" "asc") ("id" "asc")) ,T) TP) 'pass)
    (check-equal? (grule (ks '(("name" "asc") ("id" "asc")) 'after) KP) "schema-check")
    (define PT '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "tickets")))
    (check-equal? (grule `(order-by (("prio" "desc") ("id" "asc")) ,PT) TP gps) 'pass)
    (check-equal? (grule `(keyset (("handle" "asc") ("id" "asc")) (after (param "h" "text") (param "i" "int")) 5 0 ,PT)
                         '(("tenant_id" "int") ("h" "text") ("i" "int")) gps)
                  'pass))
  (test-case "a keyset over every tenant's rows leaks and is refuted by tenant-isolation"
    (check-equal? (grule (ks '(("created" "desc" "nulls_low") ("id" "desc")) 'after '(scan "pages")) KP) "tenant-isolation")
    (check-equal? (grule '(limit 3 (order-by (("id" "asc")) (scan "pages"))) TP) "tenant-isolation"))
  ;; The keyset lemma for every shape q-rules admits up to arity 3: a leading key NOT NULL or
  ;; nullable (nulls_low / nulls_high), every direction mix, after and before.
  (test-case "keyset lemma: q-render keyset-pred == q-interp's keyset meaning, arity 1-3, every shape (Z3, Q-sym)"
    (define lsch (parse-q-schema
                  (hasheq 'tables (list (hasheq 'name "t" 'columns
                                                (list (hasheq 'name "n" 'type "int" 'not_null #f) (hasheq 'name "a" 'type "int")
                                                      (hasheq 'name "b" 'type "int") (hasheq 'name "id" 'type "int" 'primary_key #t)))))))
    (define cols (q-table-cols (schema-table lsch "t")))
    (define proved
      (for*/sum ([arity '(1 2 3)] [lead '(none nulls_low nulls_high)] #:unless (and (= arity 1) (not (eq? lead 'none)))
                 [dirs (let loop ([k arity]) (if (= k 0) '(()) (for*/list ([d '("asc" "desc")] [r (loop (sub1 k))]) (cons d r))))]
                 [side '(after before)])
        (define names (if (eq? lead 'none) (take '("a" "b" "id") arity) (cons "n" (take '("a" "id") (sub1 arity)))))
        (define keys (for/list ([n names] [d dirs] [i (in-naturals)])
                       (if (and (= i 0) (not (eq? lead 'none))) (list n d (symbol->string lead)) (list n d))))
        (define cur (for/list ([n names]) `(param ,(string-append "p_" n) "int")))
        (keyset-lemma! `(keyset ,keys (,side ,@cur) 1 0 (scan "t")) cols)
        1))
    (check-equal? proved 76))
  ;; G2-39′ transaction semantics (q-interp.rkt q-dml / q-tx, under Q-conc)
  (test-case "G2-39′ identity counter, defaults, db-clock, changed rows, update-dirty"
    (local-require (only-in "q-interp.rkt" q-tx q-identity-sync) (only-in "q-dom.rkt" Q-conc))
    (define ts (list (dtable "t" (list (dcol "id" '(int 32 #f) #f #f) (dcol "k" '(int 32 #f) #f #f)
                                       (dcol "s" '(int 8 #f) #f #f) (dcol "v" '(text "varchar" 3) #t "utf8mb4")
                                       (dcol "m" '(datetime 6) #t #f))
                             '("id") '(("t_k" "k")) '()
                             '(("id" . identity) ("s" . (lit "1")) ("m" . db-clock)))))
    (define-values (r0 db0) (q-dml Q-conc ts (hash) '(insert "t" ("id" "k" "m") (("4" "1" null)))))
    (define db (q-identity-sync ts db0))
    (check-equal? (hash-ref db '("identity" . "t") #f) #f)
    (check-equal? (hash-ref db (cons 'identity "t")) 4)
    ;; a failed insert draws (QM-41's twin: a rollback keeps the draw)
    (define-values (tr out post)
      (q-tx Q-conc ts db '((continue (insert "t" ("k") (("1")))) (continue (insert "t" ("k") (("2")))) (fail (insert "t" ("k") (("1")))))))
    (check-equal? tr '((err dup-key) (ok 1 6) (err dup-key)))
    (check-equal? out '(rollback 3))
    (check-equal? (hash-ref post (cons 'identity "t")) 7)
    (check-equal? (hash-ref post "t") '((4 1 1 null null)))
    ;; defaults: s takes "1", m the statement's db_clock; explicit ids are refused in a transaction
    (define-values (tr2 _o2 post2) (q-tx Q-conc ts db '((continue (insert "t" ("k") (("2")))))))
    (check-equal? (cadr (hash-ref post2 "t")) '(5 2 1 null (db-clock 1)))
    (check-exn exn:fail:user? (lambda () (q-tx Q-conc ts db '((continue (insert "t" ("id" "k") (("9" "2"))))))))
    ;; changed rows (QM-42's twin) and update-dirty: same stored value -> 0 rows, no touch
    (define-values (tr3 _o3 post3)
      (q-tx Q-conc ts db '((continue (update "t" (where (= "id" 4)) (assign ("s" (lit "1")))))
                           (continue (update-dirty "t" (where (= "id" 4)) (assign ("v" (lit "   "))) (touch ("m" (db-clock)))))
                           (continue (update-dirty "t" (where (= "id" 4)) (assign ("v" (lit "     "))) (touch ("m" (db-clock)))))
                           (continue (update "t" (where (= "id" 4)) (assign ("s" (lit "1"))) (touch ("m" (db-clock))))))))
    (check-equal? tr3 '((ok 0 null) (ok 1 null) (ok 0 null) (ok 1 null)))
    (check-equal? (hash-ref post3 "t") '((4 1 1 "   " (db-clock 4))))
    (check-exn exn:fail:user? (lambda () (q-dml Q-conc ts db '(update "t" (where (= "id" 4)) (assign ("s" 2)) (touch ("m" "s"))))))
    ;; a touch value that fails its column is refused: on a non-dirty row PG never checks it
    (check-exn #rx"touch value" (lambda () (q-dml Q-conc ts db '(update-dirty "t" (where (= "id" 4)) (assign ("v" (lit "   "))) (touch ("s" (lit "200")))))))
    (check-exn #rx"touch value" (lambda () (q-tx Q-conc ts db '((continue (update-dirty "t" (where (= "id" 4)) (assign ("v" (lit "a"))) (touch ("s" null)))))))))
  ;; G2-25′ aggregate judgments over checks/qagg (issue, project: ints and a nullable text label) and
  ;; checks/qpage/pg-schema.json (tickets.prio, an enum).
  (define-runtime-path qagg-schema "../checks/qagg/schema.json")
  (define-runtime-path qagg-corpus "../checks/qagg/corpus.json")
  (define as (load-q-schema qagg-schema))
  (define AT '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "issue")))
  (define APT '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "project")))
  (define AJ `(join ,AT ,APT (= (col "l" "project_id") (col "r" "id"))))
  (define TT '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "tickets")))
  (test-case "QM-24 a group column that is neither a key, an aggregate nor determined by the keys is rejected by fd-group"
    (check-equal? (grule `(group ("project_id") ("label") (("n" (count))) ,AT) TP as) "fd-group")
    ;; the join's project key determines project's columns, not issue's
    (check-equal? (grule `(group ("r_id") ("label") (("n" (count))) ,AJ) TP as) "fd-group")
    ;; with no keys a dependent column does not type (q-core: the one row has no row to show it from)
    (check-equal? (grule `(group () ("label") (("n" (count))) ,AT) TP as) "schema-check")
    (check-equal? (grule `(group () ("x") (("n" (count))) (group () () (("x" (count))) ,AT)) TP as) "schema-check")
    ;; a projection that drops the key keeps no dependency; a union has none
    (check-equal? (grule `(group ("label") ("kind") (("n" (count))) (project ("label" "kind") ,AT)) TP as) "fd-group")
    (check-equal? (grule `(group ("id") ("label") (("n" (count))) (union-all ,AT ,AT)) TP as) "fd-group")
    ;; on the NULL-extended side of a left join an FD survives only with a non-empty NOT NULL LHS: a
    ;; keyless group's empty LHS and a nullable group key would put real rows and NULL-extended rows
    ;; in one group with different dependent values (q-render's GROUP BY on DEPS would split it)
    (check-equal? (grule `(group ("label") ("n") (("c" (count))) (left-join ,AT (group () () (("n" (count))) ,AT) (= (col "l" "id") (col "r" "n")))) TP as) "fd-group")
    (check-equal? (grule `(group ("label") ("n") (("c" (count))) (left-join ,APT (group ("label") () (("n" (count))) ,AT) (= (col "l" "id") (col "r" "n")))) TP as) "fd-group")
    (check-equal? (grule `(group ("r_label" "r_kind") ("n") (("c" (count))) (left-join ,AT (group ("label" "kind") () (("n" (count))) ,AT) (= (col "l" "id") (col "r" "n")))) TP as) "fd-group")
    ;; a right-side left join's own right side is nullable in its output: its PK FD does not survive another left join
    (check-equal? (grule `(group ("id" "r_id") ("label") (("c" (count))) (left-join ,APT (left-join ,APT ,AT (= (col "r" "project_id") (col "l" "id"))) (= (col "l" "id") (col "r" "id")))) TP as) "fd-group"))
  (test-case "QM-24 the must_reject entries of checks/qagg are rejected by their named rules (fd-group; schema-check with no keys); each 42803 hand_pg entry is one of them"
    (define c (call-with-input-file qagg-corpus read-json))
    (check-true (pair? (hash-ref c 'must_reject)))
    (for ([m (hash-ref c 'must_reject)])
      (check-equal? (grule (hash-ref m 'spec) (for/list ([p (hash-ref m 'params)]) (list (car p) (cadr p))) as)
                    (hash-ref m 'rule) (hash-ref m 'name)))
    (for ([h (hash-ref c 'hand_pg)] #:unless (equal? (hash-ref h 'sqlstate) "00000"))
      (check-not-false (findf (lambda (m) (equal? (hash-ref m 'name) (hash-ref h 'name))) (hash-ref c 'must_reject))
                       (hash-ref h 'name))))
  (test-case "QM-24 twin: dependent columns the keys determine are accepted"
    (check-equal? (grule `(group ("id") ("label" "seq_num") (("n" (count))) ,AT) TP as) 'pass)
    (check-equal? (grule `(group ("r_id") ("name" "cx") (("n" (count))) ,AJ) TP as) 'pass)
    (check-equal? (grule `(group ("pid") ("nm") (("n" (count))) (project ((as "r_id" "pid") (as "name" "nm")) ,AJ)) TP as) 'pass)
    (check-equal? (grule `(group ("id") ("name") (("i" (count-col "r_id"))) (left-join ,APT ,AT (= (col "r" "project_id") (col "l" "id")))) TP as) 'pass)
    (check-equal? (grule `(group ("project_id") ("n") (("m" (max "n"))) (group ("project_id") () (("n" (count))) ,AT)) TP as) 'pass)
    ;; left join: a right-side FD with a NOT NULL LHS survives (a scan's PK; a group keyed on a NOT NULL column)
    (check-equal? (grule `(group ("id" "r_id") ("name" "label") (("c" (count))) (left-join ,APT ,AT (= (col "r" "project_id") (col "l" "id")))) TP as) 'pass)
    (check-equal? (grule `(group ("id" "project_id") ("name" "n") (("c" (count))) (left-join ,APT (group ("project_id") () (("n" (count))) ,AT) (= (col "l" "id") (col "r" "project_id")))) TP as) 'pass)
    ;; the rejected keyless left-join form written with an aggregate over the dependent column is
    ;; accepted (the nullable-key form's aggregate twin is checks/qagg left_nullkey_max, policy and bag
    ;; legs: its non-interference proof takes seconds, too slow for a unit q-mutants reruns per mutant)
    (check-equal? (grule `(group ("label") () (("c" (count)) ("m" (max "n"))) (left-join ,AT (group () () (("n" (count))) ,AT) (= (col "l" "id") (col "r" "n")))) TP as) 'pass))
  (test-case "QM-36 min/max over an enum column are rejected by enum-agg-order"
    (check-equal? (grule `(group () () (("m" (max "prio"))) ,TT) TP gps) "enum-agg-order")
    (check-equal? (grule `(group ("id") () (("m" (min "prio"))) ,TT) TP gps) "enum-agg-order"))
  (test-case "QM-36 twin: count, count-col, an enum group key and max over an int are accepted; an enum range comparison does not type"
    (check-equal? (grule `(group ("prio") () (("n" (count)) ("c" (count-col "prio")) ("m" (max "id"))) ,TT) TP gps) 'pass)
    (check-equal? (grule `(filter (< "prio" "prio") ,TT) TP gps) "schema-check"))
  (test-case "group typing: aggregate shapes and types, duplicate outputs, group-concat unsupported, fixpoint ban, order totality"
    (check-equal? (grule `(group () () (("s" (sum "label"))) ,AT) TP as) "schema-check")
    (check-equal? (grule `(group () () (("m" (max "label"))) ,AT) TP as) "schema-check")
    (check-equal? (grule `(group () () (("x" (avg "kind"))) ,AT) TP as) "schema-check")
    (check-equal? (grule `(group ("kind") () (("kind" (count))) ,AT) TP as) "schema-check")
    (check-equal? (grule `(group () () () ,AT) TP as) "schema-check")
    (check-equal? (grule `(group-concat "label" ,AT) TP as) "schema-check")
    (check-equal? (grule `(fixpoint "fx" (project ("id") ,AT) (group ("id") () (("n" (count))) (scan "fx"))) TP as) "schema-check")
    (check-equal? (grule `(limit 5 (order-by (("project_id" "asc")) (group ("project_id") () (("n" (count))) ,AT))) TP as) 'pass)
    (check-equal? (grule `(limit 5 (order-by (("n" "asc")) (group ("project_id") () (("n" (count))) ,AT))) TP as) "limit-needs-total-order")))

;; ---------------------------------------------------------------------------
;; Rule:Err-Cooccur (G2-34; G2-DESIGN §3.6 "Static rule err-cooccur", §6.4 QM-19; DSL-KERNEL
;; `sql-errors`). A DML statement evaluates to Ok or to SqlErr(S), S the non-empty SET of violated
;; preconditions; which class the engine reports when |S| > 1 is not modelled. So the op's mapping
;; (class -> response) must give one response for every reachable S with |S| > 1. `classes` is the
;; statement's reachable class set (the caller derives it from the columns the statement writes,
;; unless a type-level fact excludes a class; G2-34 op-elab); any two of them may co-occur, so the
;; rule is: every reachable class is mapped, and when two or more are reachable they all map to the
;; same response. `mapping` is an alist class -> response (an error name). The judgment is
;; support-q, like the DML judgments above; op-elab is its caller.
;; ---------------------------------------------------------------------------
(define (reject-cooccur stmt msg)
  (parameterize ([current-stage "dml-sequent"] [current-rule "err-cooccur"] [current-expr (~s stmt)])
    (raise-diagnostic msg)))

(define-rule (err-cooccur-rule G recur) (list 'err-cooccur stmt classes mapping) ()
  => (begin
       (for ([c classes])
         (unless (assoc c mapping)
           (reject-cooccur stmt (format "SQL error class ~a of ~a maps to no response" c stmt))))
       (define rs (remove-duplicates (for/list ([c classes]) (cdr (assoc c mapping)))))
       (when (> (length rs) 1)
         (reject-cooccur stmt (format "co-occurring SQL error classes ~a of ~a map to different responses ~a"
                                      classes stmt rs)))
       (term 'err-cooccur-ok #t)))

(define derive-err-cooccur (make-judgment (list err-cooccur-rule)))

;; -> #t, or a diagnostic (stage dml-sequent, rule err-cooccur)
(define (err-cooccur stmt classes mapping)
  (term-value (expect (derive-err-cooccur #t (list 'err-cooccur stmt classes mapping) 4) 'err-cooccur-ok)))
(provide err-cooccur)

(module+ test
  (define (cooccur-rule-of classes mapping)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
      (err-cooccur 'ins classes mapping)
      'pass))
  ;; QM-19: a handler mapping too-long and not-null to different responses is rejected.
  (test-case "QM-19 err-cooccur rejects co-occurring classes mapped to different responses"
    (check-equal? (cooccur-rule-of '(too-long not-null) '((too-long . validation) (not-null . db-rejected))) "err-cooccur")
    (check-equal? (cooccur-rule-of '(dup-key too-long not-null) '((dup-key . db-rejected) (too-long . db-rejected) (not-null . lock-busy)))
                  "err-cooccur"))
  (test-case "QM-19 twin: one response for every reachable class, or a single class, passes"
    (check-equal? (cooccur-rule-of '(too-long not-null) '((too-long . db-rejected) (not-null . db-rejected) (dup-key . validation))) 'pass)
    (check-equal? (cooccur-rule-of '(too-long) '((too-long . validation) (not-null . db-rejected))) 'pass)
    (check-equal? (cooccur-rule-of '() '()) 'pass))
  (test-case "err-cooccur: a reachable class with no response is rejected"
    (check-equal? (cooccur-rule-of '(too-long fk-missing) '((too-long . db-rejected))) "err-cooccur")))
