#lang rosette
;; The Q-IR interpreter (G2-05; G2-DESIGN §3.2, Critic C8 and C13). Trusted:
;; this module IS the definition of Q-IR's meaning. It is written once against a
;; value domain D (a `qdom`) and run under two domains (q-dom.rkt):
;;   Q-sym   Rosette terms; the bag-equivalence and tenant non-interference
;;           proofs in q-core.rkt;
;;   Q-conc  concrete values; the reference evaluator of the SQL differentials
;;           (checks/q-oracle.rkt, checks `query` and `postgres`).
;; G2-05 replaced q-core.rkt's two evaluators, eval-krel (symbolic) and
;; eval-q-concrete (concrete), with this one; eval-q-concrete is deleted, and
;; checks/check-q-single-semantics.sh (QM-18) fails the `query` check if a second
;; Q-IR evaluator reappears.
;;
;; q-interp is PARAMETRIC IN (fixpoint, key_c, le_c, contains_c, dedupe), the
;; five fields of `qdom` below. Q-sym and Q-conc instantiate them; the two
;; domains differ in these parameters and nowhere else (Critic C8: the fixpoint
;; policy is not the only difference):
;;   fixpoint    the recursion policy: Q-sym unrolls to a recorded depth (an
;;               obligation assumption, labelled bounded); Q-conc iterates set
;;               union to convergence.
;;   key_c       equality of two values of one column type: Q-sym compares the
;;               integer encoding (text is an integer in Q-sym), Q-conc compares
;;               the host values exactly (`equal?`; text cells are strings).
;;               G2-22b′: at a collated text type text:<c> (q-schema.rkt), Q-conc
;;               compares q-coll's coll-key under c, and Q-sym an uninterpreted
;;               key function per collation (not injective). Every dedupe
;;               (DISTINCT, GROUP BY keys, fixpoint) and every = != in goes
;;               through key_c; the type a comparison runs at is compare-type's.
;;   le_c        the order behind < <= > >= (int only today; the collation
;;               order from G2-22). G2-22b′: at plain `text` it is code point
;;               order (Q-conc string<=?, Q-sym integer <= on the encoding), used
;;               only by class-rep below.
;;   contains_c  the restricted LIKE matcher (G2-26′): (contains e p) holds iff e
;;               LIKE CONCAT('%', p, '%') under the comparison's collation (compare-type,
;;               as =). Q-conc a window of per-character weights, no pad (q-coll
;;               coll-contains?); Q-sym an uninterpreted function with no key_c
;;               congruence. NULL on either side gives U (cmp), so contains(NULL,p)=U (A9).
;;   dedupe      DISTINCT and fixpoint dedupe, built on the domain's key_c:
;;               Q-sym keeps every row position (multiplicity 0 or 1), Q-conc
;;               keeps the first occurrence of each tuple and drops the rest.
;;               G2-22b′: the kept row SHOWS class-rep, below (deterministic).
;; Key-class representative (G2-22b′). When a dedupe (DISTINCT, GROUP BY keys,
;; fixpoint) merges rows that are key_c-equal but not equal, the row it shows
;; has, in every collated column, the code point minimum of that column over
;; the live rows of its class (per column, so possibly no single source row);
;; uncollated columns are equal across a class already. PG renders the same
;; rule as MIN(col COLLATE "C") (UTF-8 byte order = code point order). Without
;; a collated column class-rep is the row itself, so every uncollated term is
;; unchanged.
;; Three-valued logic (G2-20; G2-DESIGN §3.2, DIALECT §2). SQL NULL is the value
;; 'null (JSON null) in both domains; in Q-sym a nullable column's cell is the
;; union (if is-null 'null v), and a NOT NULL column's cell is v alone, so specs
;; without nullable columns build exactly the terms they built before. A
;; predicate denotes a Kleene value, the pair (t? . f?) with not (t? and f?):
;; T = (#t . #f), F = (#f . #t), U = (#f . #f). The Kleene connectives and the
;; NULL lifting are defined once, below, for both domains: they are not a domain
;; parameter (and they cannot live in q-dom.rkt, which requires this module).
;;   comparison  U if either side is NULL, else the domain's key_c / le_c;
;;   in          the Kleene OR of `e = m` over the members (U unless a match
;;               exists when a member or e is NULL); NOT IN is (not (in ...)),
;;               so with a NULL member it is never T;
;;   is-null, not-null  total;
;;   WHERE, the ON of join and left-join  keep T only;
;;   left-join   the inner rows, plus each live left row NULL-extended when no
;;               live right row's ON is T;
;;   key_c       under tuple-key=? (DISTINCT, GROUP BY keys, union/fixpoint
;;               dedupe, bag equality) NULL equals NULL and nothing else.
;; `support-only?` is a mode of the Q-sym proofs (a DISTINCT-topped query
;; compared by support), not a domain parameter.
;;
;; Name resolution (columns, join sides, projections) is static and lives here
;; too, because it is part of the meaning; q-core.rkt's typing and SQL renderer
;; import it from this module.
(require racket/match
         racket/list
         racket/set
         "q-schema.rkt")

(provide (struct-out qdom)
         (struct-out krow)
         op-sym
         concrete-q-ast?
         assert-concrete-ast!
         col-index-and-spec
         join-output-cols
         resolve-join-col
         resolve-single-col
         parse-project-item
         all-and
         tuple-key=?
         tuple-equal?
         class-rep
         sql-null?
         q-interp
         (struct-out dcol)
         (struct-out dtable)
         dml-eval
         dml-where
         q-dml
         q-tx q-tx-locks q-identity-sync
         order-spec order-before? row-expand group-cols)

(current-bitwidth #f)

;; fixpoint:  (linear? base-rows step dedupe) -> rows, where step : rows -> rows
;;            evaluates the recursive step with the CTE bound to its argument,
;;            dedupe : rows -> rows, and linear? says the step scans the CTE once.
;; key=:      (a b type) -> D-bool   key_c
;; le:        (a b type) -> D-bool   le_c, a <= b
;; contains:  (x p type) -> D-bool   contains_c, at the comparison's type
;; dedupe:    (rows types) -> rows
(struct qdom (fixpoint key= le contains dedupe))

;; A K-relation row: a tuple and its multiplicity (a D-value).
(struct krow (tuple mult) #:transparent)

(define (op-sym x)
  (cond [(symbol? x) x]
        [(string? x) (string->symbol x)]
        [else #f]))

(define (concrete-q-ast? x)
  (and (concrete? x)
       (cond [(pair? x) (and (concrete-q-ast? (car x)) (concrete-q-ast? (cdr x)))]
             [else (or (null? x) (symbol? x) (string? x) (exact-integer? x) (boolean? x))])))

(define (assert-concrete-ast! q)
  (unless (concrete-q-ast? q)
    (error 'q-core "expected a concrete query AST")))

(define (col-index-and-spec cols name)
  ;; for/first and or each pass a single value, so find the pair first and
  ;; split it into two values afterwards.
  (define hit
    (for/first ([c cols] [i (in-naturals)] #:when (equal? (q-col-name c) name))
      (cons i c)))
  (unless hit (error 'q-core "unknown column: ~a" name))
  (values (car hit) (cdr hit)))

(define (fresh-right-name base used)
  (if (not (set-member? used base))
      base
      (let loop ([k 1])
        (define cand (if (= k 1) (format "r_~a" base) (format "r~a_~a" k base)))
        (if (set-member? used cand) (loop (add1 k)) cand))))

(define (join-output-cols lcols rcols)
  (define init-used (list->set (map q-col-name lcols)))
  (define-values (rev-r _)
    (for/fold ([acc '()] [used init-used]) ([rc rcols])
      (define nm (fresh-right-name (q-col-name rc) used))
      (values (cons (struct-copy q-col rc [name nm]) acc)
              (set-add used nm))))
  (append lcols (reverse rev-r)))

(define (parse-qualified-ref ref)
  (match ref
    [(list (app op-sym 'col) side col)
     (unless (string? col) (error 'q-core "invalid column ref: ~s" ref))
     (match (op-sym side)
       [(or 'l 'lhs) (values 'left col)]
       [(or 'r 'rhs) (values 'right col)]
       [_ (error 'q-core "invalid join side in column ref: ~s" ref)])]
    [(? string? s)
     (cond
       [(regexp-match #px"^(l|lhs)\\.([a-z][a-z0-9_]*)$" s)
        => (lambda (m) (values 'left (third m)))]
       [(regexp-match #px"^(r|rhs)\\.([a-z][a-z0-9_]*)$" s)
        => (lambda (m) (values 'right (third m)))]
       [else (values 'any s)])]
    [_ (values #f #f)]))

(define (resolve-join-col ref lcols rcols)
  (define-values (side name) (parse-qualified-ref ref))
  (case side
    [(left)
     (define-values (idx c) (col-index-and-spec lcols name))
     (values 'left idx c)]
    [(right)
     (define-values (idx c) (col-index-and-spec rcols name))
     (values 'right idx c)]
    [(any)
     (define li (for/first ([c lcols] [i (in-naturals)] #:when (equal? (q-col-name c) name)) (cons i c)))
     (define ri (for/first ([c rcols] [i (in-naturals)] #:when (equal? (q-col-name c) name)) (cons i c)))
     (cond
       [(and li ri) (error 'q-core "ambiguous column ~a in join predicate; qualify with l.~a or r.~a" name name name)]
       [li (values 'left (car li) (cdr li))]
       [ri (values 'right (car ri) (cdr ri))]
       [else (error 'q-core "unknown column ~a in join predicate" name)])]
    [else (error 'q-core "invalid join column ref: ~s" ref)]))

(define (resolve-single-col ref cols)
  (match ref
    [(list (app op-sym 'col) col)
     (unless (string? col) (error 'q-core "invalid column ref: ~s" ref))
     (col-index-and-spec cols col)]
    [(? string? s)
     (col-index-and-spec cols s)]
    [_ (error 'q-core "invalid column ref: ~s" ref)]))

(define (parse-project-item item cols)
  (match item
    [(list (app op-sym 'as) src dst)
     (unless (and (string? src) (valid-ident? dst))
       (error 'q-core "invalid project alias: ~s" item))
     (define-values (idx c) (col-index-and-spec cols src))
     (values idx (struct-copy q-col c [name dst] [check #f] [pk? #f]))]
    [(? string? src)
     (define-values (idx c) (col-index-and-spec cols src))
     (values idx (struct-copy q-col c [check #f] [pk? #f]))]
    [_ (error 'q-core "invalid project item: ~s" item)]))

;; G2-25′: the columns of (group KEYS DEPS AGGS rel) over rel's columns: the keys, the dependent
;; columns, then one per aggregate (count, count-col: int NOT NULL; sum: int; min, max: the column's
;; type; sum/min/max NOT NULL only over a NOT NULL column with keys, as a keyed group is never empty).
(define (group-cols keys deps aggs cols)
  (define (col n) (let-values ([(_ c) (col-index-and-spec cols n)]) (struct-copy q-col c [check #f] [pk? #f])))
  (append (map col keys) (map col deps)
          (for/list ([a aggs])
            (match-define (list name (list (app op-sym fn) c ...)) a)
            (define sc (and (pair? c) (col (car c))))
            (define pii (if (and sc (col-has-tag? sc "pii")) '("pii") '()))
            (if (memq fn '(count count-col))
                (q-col name 'int #t pii #f #f '())
                (q-col name (if (eq? fn 'sum) 'int (q-col-type sc)) (and (pair? keys) (q-col-not-null? sc)) pii #f #f '())))))

(define (count-scans target q)
  (match q
    [(list (app op-sym 'scan) tbl) (if (equal? tbl target) 1 0)]
    [(list (app op-sym 'filter) _ rel) (count-scans target rel)]
    [(list (app op-sym 'project) _ rel) (count-scans target rel)]
    [(list (app op-sym 'distinct) rel) (count-scans target rel)]
    [(list (app op-sym (or 'group-sum 'group)) _ _ _ rel) (count-scans target rel)]
    [(list (app op-sym (or 'join 'left-join)) lhs rhs _) (+ (count-scans target lhs) (count-scans target rhs))]
    [(list (app op-sym 'union-all) lhs rhs) (+ (count-scans target lhs) (count-scans target rhs))]
    [(list (app op-sym 'fixpoint) name base step)
     (+ (count-scans target base) (if (equal? name target) 0 (count-scans target step)))]
    [_ 0]))

;; ---------------------------------------------------------------------------
;; The interpreter
;; ---------------------------------------------------------------------------

(define (all-and xs)
  (if (null? xs) #t (apply && xs)))

(define (sql-null? v) (eq? v 'null))
(define (k3 b) (cons b (! b)))
(define k3-u (cons #f #f))
(define (->k3 v) (cond [(pair? v) v] [(sql-null? v) k3-u] [else (k3 v)]))
(define (k3->v a) (if (pair? a) (if (car a) #t (if (cdr a) #f 'null)) a))
(define (k3-not a) (cons (cdr a) (car a)))
(define (k3-and a b) (cons (&& (car a) (car b)) (|| (cdr a) (cdr b))))
(define (k3-or a b) (cons (|| (car a) (car b)) (&& (cdr a) (cdr b))))

(define (collate-form? e) (and (pair? e) (eq? (op-sym (car e)) 'collate)))

;; G2-22b′: the type a comparison's key_c runs at. An explicit (collate e c) operand decides; else a
;; collated operand (a column) decides over a plain one (a parameter takes the collation of what it is
;; compared with); else the left operand's type. Two different collations with no explicit collate are
;; rejected by q-rules (coll-explicit) before a query runs.
(define (compare-type a ta b tb)
  (cond [(collate-form? a) ta]
        [(collate-form? b) tb]
        [(type-collation ta) ta]
        [(type-collation tb) tb]
        [else ta]))

(define (tuple-key=? key= t1 t2 types)
  (all-and (for/list ([a t1] [b t2] [ty types])
             (if (|| (sql-null? a) (sql-null? b)) (&& (sql-null? a) (sql-null? b)) (key= a b ty)))))

(define (tuple-equal? D t1 t2 types)
  (tuple-key=? (qdom-key= D) t1 t2 types))

;; the tuple row i of rows shows after a dedupe at types (see "Key-class representative" above)
(define (class-rep le key= rows i types)
  (define ti (krow-tuple (list-ref rows i)))
  (if (not (ormap type-collation types))
      ti
      (for/fold ([acc ti]) ([rj rows])
        (define tj (krow-tuple rj))
        (define same? (&& (> (krow-mult rj) 0) (tuple-key=? key= tj ti types)))
        (for/list ([a acc] [b tj] [t types])
          (if (type-collation t)
              (if (|| (! same?) (sql-null? a) (sql-null? b)) a (if (le a b 'text) a b))
              a)))))

;; Predicate -> (values D-value type): a Kleene pair for a predicate, else a
;; value. The type is the left operand's, as the typing in q-core.rkt requires
;; both operands of = != < <= > >= (and an `in` and its members) to agree.
(define (eval-pred D expr params-env resolve-val)
  (define key= (qdom-key= D))
  (define le (qdom-le D))
  (define (ev e) (eval-pred D e params-env resolve-val))
  (define (cmp f va vb ta)
    (if (|| (sql-null? va) (sql-null? vb)) k3-u (k3 (f va vb ta))))
  (define (binop a b f)
    (define-values (va ta) (ev a))
    (define-values (vb tb) (ev b))
    (values (cmp f (k3->v va) (k3->v vb) (compare-type a ta b tb)) 'bool))
  (define (conn a b f)
    (define-values (va _a) (ev a))
    (define-values (vb _b) (ev b))
    (values (f (->k3 va) (->k3 vb)) 'bool))
  (match expr
    [(? boolean? b) (values b 'bool)]
    [(? exact-integer? n) (values n 'int)]
    ['null (values 'null 'null)]
    [(list (app op-sym 'collate) a (? string? c))
     (define-values (va _) (ev a))
     (values va (collated-text-type c))]
    [(list (app op-sym 'param) name type)
     (define n (if (symbol? name) (symbol->string name) name))
     (values (hash-ref params-env n) (parse-q-type type))]
    [(list (app op-sym 'not) a)
     (define-values (va _) (ev a))
     (values (k3-not (->k3 va)) 'bool)]
    [(list (app op-sym 'and) a b) (conn a b k3-and)]
    [(list (app op-sym 'or) a b) (conn a b k3-or)]
    [(list (app op-sym (and o (or 'is-null 'not-null))) a)
     (define-values (va _) (ev a))
     (values (k3 (if (eq? o 'is-null) (sql-null? (k3->v va)) (! (sql-null? (k3->v va))))) 'bool)]
    [(list (app op-sym 'in) a (? list? ms))
     (define-values (va ta) (ev a))
     (values (for/fold ([acc (k3 #f)]) ([m ms])
               (define-values (vm _) (ev m))
               (k3-or acc (cmp key= (k3->v va) vm ta)))
             'bool)]
    [(list (app op-sym '=) a b) (binop a b key=)]
    [(list (app op-sym '!=) a b) (binop a b (lambda (x y t) (! (key= x y t))))]
    [(list (app op-sym '<) a b) (binop a b (lambda (x y t) (! (le y x t))))]
    [(list (app op-sym '<=) a b) (binop a b le)]
    [(list (app op-sym '>) a b) (binop a b (lambda (x y t) (! (le x y t))))]
    [(list (app op-sym '>=) a b) (binop a b (lambda (x y t) (le y x t)))]
    [(list (app op-sym 'contains) a b) (binop a b (qdom-contains D))]
    [(list (app op-sym (and o (or 'row< 'row>))) (? pair? as) (? pair? bs)) (ev (row-expand o as bs))]
    [ref (resolve-val ref)]))

;; Q-IR query -> list of krows. db maps each table name to its krows.
(define (q-interp D q db schema params-env #:support-only? [support-only? #f])
  (assert-concrete-ast! q)
  (define dedupe (qdom-dedupe D))
  (define (go node cur-db cur-schema)
    (match node
      [(list (app op-sym 'scan) tbl)
       (values (hash-ref cur-db tbl) (q-table-cols (schema-table cur-schema tbl)))]
      [(list (app op-sym 'filter) pred rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (define out
         (for/list ([r rows])
           (define tup (krow-tuple r))
           (define-values (ok _)
             (eval-pred D pred params-env
                        (lambda (ref)
                          (define-values (idx c) (resolve-single-col ref cols))
                          (values (list-ref tup idx) (q-col-type c)))))
           (krow tup (if (car (->k3 ok)) (krow-mult r) 0))))
       (values out cols)]
      [(list (app op-sym 'project) items rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (define specs (for/list ([it items])
                       (define-values (idx c) (parse-project-item it cols))
                       (cons idx c)))
       (define idxs (map car specs))
       (define out-cols (map cdr specs))
       (define out
         (for/list ([r rows])
           (define tup (krow-tuple r))
           (krow (for/list ([idx idxs]) (list-ref tup idx)) (krow-mult r))))
       (values out out-cols)]
      [(list (app op-sym (and kind (or 'join 'left-join))) lhs rhs on-pred)
       (define-values (lrows lcols) (go lhs cur-db cur-schema))
       (define-values (rrows rcols) (go rhs cur-db cur-schema))
       (define out-cols (join-output-cols lcols rcols))
       (define (on? lt rt)
         (define-values (ok _)
           (eval-pred D on-pred params-env
                      (lambda (ref)
                        (define-values (side idx c) (resolve-join-col ref lcols rcols))
                        (values (list-ref (if (eq? side 'left) lt rt) idx)
                                (q-col-type c)))))
         (car (->k3 ok)))
       (define out
         (for*/list ([lr lrows] [rr rrows])
           (define lt (krow-tuple lr))
           (define rt (krow-tuple rr))
           (define ok (on? lt rt))
           (define mult
             (if support-only?
                 (if (&& ok (> (krow-mult lr) 0) (> (krow-mult rr) 0)) 1 0)
                 (if ok (* (krow-mult lr) (krow-mult rr)) 0)))
           (krow (append lt rt) mult)))
       (define ext
         (for/list ([lr (if (eq? kind 'left-join) lrows '())])
           (define hit (for/fold ([h #f]) ([rr rrows])
                         (|| h (&& (> (krow-mult rr) 0) (on? (krow-tuple lr) (krow-tuple rr))))))
           (krow (append (krow-tuple lr) (map (lambda (_c) 'null) rcols))
                 (if (|| hit (<= (krow-mult lr) 0)) 0 (if support-only? 1 (krow-mult lr))))))
       (values (append out ext) out-cols)]
      [(list (app op-sym 'distinct) rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (if support-only?
           (values rows cols)
           (values (dedupe rows (map q-col-type cols)) cols))]
      [(list (app op-sym 'group-sum) key-cols sum-col alias rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (define key-info
         (for/list ([k key-cols])
           (define-values (idx c) (col-index-and-spec cols k))
           (cons idx (struct-copy q-col c [check #f] [pk? #f]))))
       (define key-idxs (map car key-info))
       (define key-specs (map cdr key-info))
       (define key-types (map q-col-type key-specs))
       (define-values (sum-idx scol) (col-index-and-spec cols sum-col))
       (define (extract-key tup) (for/list ([i key-idxs]) (list-ref tup i)))
       ;; G2-22b′: the group's shown key is class-rep over the live rows' keys
       (define key-rows (for/list ([r rows]) (krow (extract-key (krow-tuple r)) (krow-mult r))))
       (define out-rows
         (for/list ([ri rows] [i (in-naturals)])
           (define ki (extract-key (krow-tuple ri)))
           (define ki-rep (class-rep (qdom-le D) (qdom-key= D) key-rows i key-types))
           (define mi (krow-mult ri))
           (define seen?
             (for/fold ([acc #f]) ([j (in-range i)])
               (define rj (list-ref rows j))
               (|| acc (&& (> (krow-mult rj) 0)
                           (tuple-equal? D (extract-key (krow-tuple rj)) ki key-types)))))
           (define total
             (for/fold ([acc 0]) ([rj rows])
               (define rj-key (extract-key (krow-tuple rj)))
               (+ acc (if (tuple-equal? D rj-key ki key-types)
                          (* (krow-mult rj) (list-ref (krow-tuple rj) sum-idx))
                          0))))
           (krow (append ki-rep (list total))
                 (if (&& (> mi 0) (! seen?)) 1 0))))
       (define sum-tags (if (col-has-tag? scol "pii") '("pii") '()))
       (values out-rows (append key-specs (list (q-col alias 'int #t sum-tags #f #f '()))))]
      ;; G2-25′ aggregates: one row per key_c class of KEYS showing class-rep, or exactly one row when
      ;; KEYS is empty (even over no rows); a DEPS column shows the row's own value (q-rules fd-group
      ;; admits only columns the keys determine). count sums the live multiplicities; count-col, sum,
      ;; min and max read the live non-NULL values only, and sum/min/max are NULL when there are none.
      ;; min/max order by le_c (q-rules rejects them on an enum).
      [(list (app op-sym 'group) keys deps aggs rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (define (idx n) (let-values ([(i _) (col-index-and-spec cols n)]) i))
       (define kis (map idx keys))
       (define types (for/list ([i kis]) (q-col-type (list-ref cols i))))
       (define (key-of r) (for/list ([i kis]) (list-ref (krow-tuple r) i)))
       (define (agg a ms)
         (match-define (list _ (list (app op-sym fn) c ...)) a)
         (define vi (and (pair? c) (idx (car c))))
         (define t (and vi (q-col-type (list-ref cols vi))))
         (for/fold ([acc (if (memq fn '(count count-col)) 0 'null)]) ([r rows] [m ms])
           (define v (if vi (list-ref (krow-tuple r) vi) 0))
           (define live (&& (> m 0) (! (sql-null? v))))
           (case fn
             [(count) (+ acc m)]
             [(count-col) (+ acc (if live m 0))]
             [(sum) (if live (+ (if (sql-null? acc) 0 acc) (* m v)) acc)]
             [else (if live (if (sql-null? acc) v (if (if (eq? fn 'min) ((qdom-le D) v acc t) ((qdom-le D) acc v t)) v acc)) acc)])))
       (values
        (if (null? keys)
            (list (krow (for/list ([a aggs]) (agg a (map krow-mult rows))) 1))
            (for/list ([ri rows] [i (in-naturals)])
              (define (same? rj) (tuple-equal? D (key-of rj) (key-of ri) types))
              (define seen? (for/fold ([acc #f]) ([rj (take rows i)]) (|| acc (&& (> (krow-mult rj) 0) (same? rj)))))
              (krow (append (class-rep (qdom-le D) (qdom-key= D) (map (lambda (r) (krow (key-of r) (krow-mult r))) rows) i types)
                            (for/list ([d deps]) (list-ref (krow-tuple ri) (idx d)))
                            (for/list ([a aggs]) (agg a (for/list ([rj rows]) (if (same? rj) (krow-mult rj) 0)))))
                    (if (&& (> (krow-mult ri) 0) (! seen?)) 1 0))))
        (group-cols keys deps aggs cols))]
      [(list (app op-sym 'union-all) lhs rhs)
       (define-values (lrows lcols) (go lhs cur-db cur-schema))
       (define-values (rrows _rcols) (go rhs cur-db cur-schema))
       (values (append lrows rrows) lcols)]
      [(list (app op-sym 'fixpoint) name base step)
       (define-values (brows bcols) (go base cur-db cur-schema))
       (define btypes (map q-col-type bcols))
       (define ext-schema (schema-extend cur-schema (q-table name bcols)))
       (define (step-of rows)
         (define-values (step-rows _sc) (go step (hash-set cur-db name rows) ext-schema))
         step-rows)
       ;; G2-22b′: the fixpoint's dedupe, at every step and on the result, is key_c's (QM-44).
       (define (fp-dedupe rows) (dedupe rows btypes))
       (define all-rows
         ((qdom-fixpoint D) (= (count-scans name step) 1) brows step-of fp-dedupe))
       (values (if support-only? all-rows (fp-dedupe all-rows)) bcols)]))
  (define-values (rows _cols) (order-top D q params-env (lambda (n) (go n db schema))))
  rows)

;; ---------------------------------------------------------------------------
;; DML with strict-mode outcomes (G2-23′; G2-DAG-PG row G2-23′, G2-DESIGN §3.6, Critic C5)
;; ---------------------------------------------------------------------------
;; Concrete only in G2-23′: no Q-sym proof is stated over a DML statement yet (the op elaborator
;; G2-34 and sir-eval G2S-06′a consume it). The WHERE predicate is eval-pred above, under the
;; caller's domain; q-rules' unsigned-arith-proved runs dml-eval and dml-where under Q-sym.
;; A table is a dtable of typed columns (dcol): type is q-import's type term ((int bits unsigned?),
;; (decimal p s unsigned?), (text kind len), (date), (datetime fsp), (timestamp fsp), ...); keys are
;; the primary key, named unique keys ((name . cols) ...) and named foreign keys
;; ((name cols ref-table ref-cols) ...).
;; A written value is a literal under the column type (DECIDE: emulated prepares inline literals):
;; a string, SQL NULL, or an exact integer from arithmetic. Coercion gives the stored value or the
;; set of violated classes (compiler/sql-classes.rktd, kind stmt):
;;   NULL          not-null on a NOT NULL column; a column an insert does not list takes its
;;                 default (G2-39′, below), else NULL (MySQL 1364 is class not-null, E-4)
;;   int family    [+-]digits in the MySQL type's range, else out-of-range; no digit: bad-param
;;   decimal(p,s)  [+-]digits[.digits], rounded half away from zero to s places, then |v| < 10^(p-s)
;;                 and v >= 0 when unsigned, else out-of-range; no digit: bad-param
;;   varchar(n)    at most n characters; longer is too-long unless every character past n is a
;;                 space, which is cut (MySQL note 1265; PG's varchar rule); on utf8mb3 a character
;;                 above U+FFFF is bad-string. Both may hold
;;   *text         any length up to the kind's byte limit (past it: refused, PG text has none)
;;   date          YYYY-MM-DD, a Gregorian date with year >= 1, else bad-date; datetime/timestamp
;;                 YYYY-MM-DD HH:MM:SS, hour <= 23, and for timestamp the MySQL range
;;                 1970-01-01 00:00:01 .. 2038-01-19 03:14:07 (UTC, S0), else bad-date; no digit:
;;                 bad-date
;; Anything else is REFUSED (raise), never given a meaning: latin1 text, char(n), bool, enum, float
;; and json columns, and spellings the engines read differently (spaces, 'NaN', 'today', hour 24,
;; second 60, exponents).
;; A statement (q-dml) is atomic: SqlErr(S), S the classes violated over all its rows and columns
;; (which one an engine reports is not modelled), and nothing written; else Ok and the new
;; database. dup-key: two rows agree on every cell of the primary or a unique key, none NULL.
;; fk-missing: a written row's foreign-key cells are all non-NULL and no parent row matches.
;;   (insert T (C ...) ((V ...) ...))
;;   (update T (where P) (assign (C E) ...))   E: (lit "s") | null | integer | column | (add E E)
;;                                                | (sub E E); arithmetic on int-family values only
;; An update may not assign a primary, unique or referenced column (the engines check uniqueness
;; row by row, in an order neither defines): refused. Key columns of text type need collation
;; keys (G2-22b′): refused.
;; A transaction (q-tx) runs statements in order, each marked fail or continue (A6, E-7): after an
;; SqlErr, `continue` (a swallow, or an on arm that is neither fail nor abort) keeps the statement
;; post-state (the statement wrote nothing) and goes on; `fail` ends the op and rolls the whole
;; transaction back.
;; Transaction semantics (G2-39′; G2-DAG-PG row G2-39′, Critic C6, C7, C19, RATIFY Q1):
;;   defaults      a dtable's ((col . spec) ...): `identity` (at most one, an int primary-key column),
;;                 `db-clock`, or (lit "s"), coerced as a written literal. An insert that does not
;;                 list a column takes its default.
;;   counter       each identity table has a counter, kept in the database under (identity . T) and
;;                 0 when absent. An insert draws one value per row (first + 1, ...) on EVERY attempt:
;;                 the draw stands when the statement fails and when the transaction rolls back
;;                 (q-tx keeps it). Explicit ids are a load only (q-dml; q-identity-sync then sets the
;;                 counter to the greatest id, PG's setval); q-tx refuses them.
;;   db-clock      statement i of a q-tx reads its own db_clock input, the opaque value (db-clock i)
;;                 (PG statement_timestamp(); never the transaction start). It is written only to a
;;                 datetime(6) / timestamp(6) column, unchecked (an assumption: the clock is in range).
;;   affected      Ok(affected, last-id): an insert's rows; an update's CHANGED rows, those whose
;;                 stored tuple differs (equal?, so text compares as binary, PG "C") (A7). last-id is
;;                 the first identity value an insert drew, else NULL.
;;   update-dirty  (update-dirty T (where P) (assign ...) [(touch ...)]): as update, but a matched row
;;                 whose assigned STORED values all equal the pre-row's is left as it is, touch
;;                 included. `update` (update-present) writes assign and touch on every matched row.
;;                 Touch values are row-independent (literals, NULL, integers, (db-clock)); one that
;;                 fails its column's coercion is refused (PG raises it at bind for some classes and
;;                 on written rows only for others).
(struct dcol (name type nullable? charset) #:transparent)
(struct dtable (name cols primary uniques fks defaults) #:transparent)

(define (refuse fmt . args)
  (raise-user-error 'q-dml (apply format fmt args)))

(define (dtable-of schema t)
  (or (for/first ([tb schema] #:when (equal? (dtable-name tb) t)) tb)
      (refuse "unknown table ~s" t)))

(define (dcol-pos tb c)
  (or (for/first ([x (dtable-cols tb)] [i (in-naturals)] #:when (equal? (dcol-name x) c)) i)
      (refuse "~a: unknown column ~s" (dtable-name tb) c)))

(define (dcol-of tb c) (list-ref (dtable-cols tb) (dcol-pos tb c)))

(define (no-digit? s) (not (regexp-match? #px"[0-9]" s)))
(define engine-words #px"(?i:nan|inf|epoch|now|today|tomorrow|yesterday|allballs)")

(define (decimal-literal s)
  (define m (regexp-match #px"^([+-]?)([0-9]*)(?:\\.([0-9]*))?$" s))
  (and m (not (no-digit? s))
       (let* ([ip (caddr m)] [fp (or (cadddr m) "")]
              [mag (+ (if (equal? ip "") 0 (string->number ip 10))
                      (if (equal? fp "") 0 (/ (string->number fp 10) (expt 10 (string-length fp)))))])
         (if (equal? (cadr m) "-") (- mag) mag))))

(define (round-half-away x s)
  (define k (expt 10 s))
  (define r (floor (+ (* (abs x) k) 1/2)))
  (/ (if (negative? x) (- r) r) k))

(define (leap? y) (and (zero? (modulo y 4)) (or (not (zero? (modulo y 100))) (zero? (modulo y 400)))))
(define (ymd-ok? y m d)
  (and (>= y 1) (<= 1 m 12)
       (<= 1 d (case m [(2) (if (leap? y) 29 28)] [(4 6 9 11) 30] [else 31]))))

(define text-byte-limits
  '(("tinytext" . 255) ("text" . 65535) ("mediumtext" . 16777215) ("longtext" . 4294967295)))

;; column, value -> (cons 'ok stored) | (cons 'err classes)
(define (dml-coerce col v)
  (define t (dcol-type col))
  (define who (dcol-name col))
  (define (err . cs) (cons 'err cs))
  (define (lit!) (unless (string? v) (refuse "~a: a ~s value must be a literal string, got ~s" who t v)))
  (define (spelling!) (refuse "~a: literal ~s is outside the modelled spellings for ~s" who v t))
  (cond
    [(sql-null? v) (if (dcol-nullable? col) (cons 'ok 'null) (err 'not-null))]
    [(and (pair? v) (eq? (car v) 'db-clock))
     (if (member t '((datetime 6) (timestamp 6))) (cons 'ok v) (refuse "~a: db-clock into ~s (fsp 6 only)" who t))]
    [(and (string? v) (not (eq? (car t) 'text)) (regexp-match? engine-words v)) (spelling!)]
    [else
     (match t
       [(list 'int bits u?)
        (define n (cond [(exact-integer? v) v]
                        [(and (string? v) (regexp-match? #px"^[+-]?[0-9]+$" v)) (string->number v 10)]
                        [(and (string? v) (no-digit? v)) #f]
                        [else (spelling!)]))
        (define lo (if u? 0 (- (expt 2 (sub1 bits)))))
        (define hi (if u? (sub1 (expt 2 bits)) (sub1 (expt 2 (sub1 bits)))))
        (cond [(not n) (err 'bad-param)] [(<= lo n hi) (cons 'ok n)] [else (err 'out-of-range)])]
       [(list 'decimal p s u?)
        (lit!)
        (define x (decimal-literal v))
        (cond [x (define r (round-half-away x s))
                 (if (or (>= (abs r) (expt 10 (- p s))) (and u? (negative? r))) (err 'out-of-range) (cons 'ok r))]
              [(no-digit? v) (err 'bad-param)]
              [else (spelling!)])]
       [(list 'text kind n)
        (lit!)
        (define cs (dcol-charset col))
        (unless (member cs '("utf8mb3" "utf8mb4")) (refuse "~a: text writes on charset ~a are not modelled" who cs))
        (when (regexp-match? #rx"\0" v) (refuse "~a: NUL in a text literal" who))
        (define bad-string? (and (equal? cs "utf8mb3") (for/or ([ch (in-string v)]) (> (char->integer ch) #xFFFF))))
        (define stored
          (cond
            [(equal? kind "varchar")
             (cond [(<= (string-length v) n) v]
                   [(regexp-match? #px"^ *$" (substring v n)) (substring v 0 n)]
                   [else #f])]
            [(assoc kind text-byte-limits)
             (if (<= (bytes-length (string->bytes/utf-8 v)) (cdr (assoc kind text-byte-limits))) v
                 (refuse "~a: ~a past its byte limit is not modelled on PG" who kind))]
            [else (refuse "~a: ~a(n) writes are not modelled (MySQL CHAR strips trailing spaces)" who kind)]))
        (define cls (append (if stored '() '(too-long)) (if bad-string? '(bad-string) '())))
        (if (null? cls) (cons 'ok stored) (apply err cls))]
       [(list 'date)
        (lit!)
        (define m (regexp-match #px"^([0-9]{4})-([0-9]{2})-([0-9]{2})$" v))
        (cond [m (if (apply ymd-ok? (map string->number (cdr m))) (cons 'ok v) (err 'bad-date))]
              [(no-digit? v) (err 'bad-date)]
              [else (spelling!)])]
       [(list (and k (or 'datetime 'timestamp)) _fsp)
        (lit!)
        (define m (regexp-match #px"^([0-9]{4})-([0-9]{2})-([0-9]{2}) ([0-9]{2}):([0-9]{2}):([0-9]{2})$" v))
        (cond
          [m (match-define (list y mo d h mi sec) (map string->number (cdr m)))
             (when (or (= h 24) (= sec 60)) (spelling!))
             (if (and (ymd-ok? y mo d) (<= h 23) (<= mi 59) (<= sec 59)
                      (or (eq? k 'datetime)
                          (and (string<=? "1970-01-01 00:00:01" v) (string<=? v "2038-01-19 03:14:07"))))
                 (cons 'ok v)
                 (err 'bad-date))]
          [(no-digit? v) (err 'bad-date)]
          [else (spelling!)])]
       [_ (refuse "~a: writes to a ~s column are not modelled" who t)])]))

(define (key-cells tb row cols)
  (for/list ([c cols])
    (define i (dcol-pos tb c))
    (when (eq? (car (dcol-type (list-ref (dtable-cols tb) i))) 'text)
      (refuse "~a: key column ~a is text (a dtable has no collation; a text key is keyed on <col>__k, typed DDL only: G2-22b′)" (dtable-name tb) c))
    (list-ref row i)))

(define (dup-key? tb rows)
  (for/or ([k (cons (dtable-primary tb) (map cdr (dtable-uniques tb)))] #:when (pair? k))
    (let loop ([seen '()] [rs rows])
      (cond [(null? rs) #f]
            [else (define ks (key-cells tb (car rs) k))
                  (cond [(ormap sql-null? ks) (loop seen (cdr rs))]
                        [(member ks seen) #t]
                        [else (loop (cons ks seen) (cdr rs))])]))))

;; db: the statement's post-state candidate (a parent may be the table itself)
(define (fk-missing? schema db tb written)
  (for*/or ([fk (dtable-fks tb)] [r written])
    (match-define (list _name cols rt rcols) fk)
    (define vals (key-cells tb r cols))
    (define ptb (dtable-of schema rt))
    (and (not (ormap sql-null? vals))
         (not (for/or ([pr (hash-ref db rt '())]) (equal? (key-cells ptb pr rcols) vals))))))

(define (referenced? schema t c)
  (for*/or ([tb schema] [fk (dtable-fks tb)])
    (and (equal? (caddr fk) t) (member c (cadddr fk)) #t)))

;; E on the pre-row (works on Rosette integers too: q-rules' proof runs it under Q-sym)
(define (dml-eval tb e row [clock #f])
  (define (int-operand x)
    (when (and (string? x) (not (eq? (car (dcol-type (dcol-of tb x))) 'int)))
      (refuse "~a: arithmetic on non-integer column ~a" (dtable-name tb) x))
    (dml-eval tb x row clock))
  (match e
    ['null 'null]
    [(list (app op-sym 'db-clock)) (or clock (refuse "db-clock outside a transaction"))]
    [(? exact-integer? n) n]
    [(list (app op-sym 'lit) (? string? s)) s]
    [(list (app op-sym (and o (or 'add 'sub))) a b)
     (define x (int-operand a))
     (define y (int-operand b))
     (cond [(or (sql-null? x) (sql-null? y)) 'null]
           [(not (and (integer? x) (integer? y))) (refuse "arithmetic on a non-integer value in ~s" e)]
           [(eq? o 'add) (+ x y)]
           [else (- x y)])]
    [(? string? c) (list-ref row (dcol-pos tb c))]
    [_ (refuse "unknown DML expression ~s" e)]))

;; P on a row: a D-bool, true when P is T (3VL; only T selects)
(define (dml-where D tb pred row)
  (define-values (ok _t)
    (eval-pred D pred (hash)
               (lambda (ref)
                 (define c (match ref [(? string? s) s] [(list (app op-sym 'col) (? string? s)) s]
                              [_ (refuse "unknown WHERE operand ~s" ref)]))
                 (define i (dcol-pos tb c))
                 (values (list-ref row i) (car (dcol-type (list-ref (dtable-cols tb) i)))))))
  (car (->k3 ok)))

;; the identity column of a table, or #f; it must be an int primary-key column
(define (identity-col tb)
  (define c (for/first ([d (dtable-defaults tb)] #:when (eq? (cdr d) 'identity)) (car d)))
  (when (and c (not (and (member c (dtable-primary tb)) (eq? (car (dcol-type (dcol-of tb c))) 'int))))
    (refuse "~a: identity column ~a is not an int primary-key column" (dtable-name tb) c))
  c)

(define (errs-of cells) (append* (for/list ([x cells] #:when (eq? (car x) 'err)) (cdr x))))

;; -> (values (list 'ok affected last-id) db') | (values (cons 'err S) db*), S a sorted list of
;; classes, db* the database with only the identity draw applied (it never rolls back)
(define (q-dml D schema db stmt #:clock [clock #f])
  ;; PG makes every primary-key column NOT NULL; a schema saying otherwise is refused, not read
  (for* ([tb schema] [c (dtable-primary tb)] #:when (dcol-nullable? (dcol-of tb c)))
    (refuse "~a: primary-key column ~a is declared nullable" (dtable-name tb) c))
  (define (finish tb rows written errs result db0)
    (define post (hash-set db0 (dtable-name tb) rows))
    (define S (sort (remove-duplicates
                     (append errs
                             (if (dup-key? tb rows) '(dup-key) '())
                             (if (fk-missing? schema post tb written) '(fk-missing) '())))
                    symbol<?))
    (if (null? S) (values result post) (values (cons 'err S) db0)))
  (match stmt
    [(list (app op-sym 'insert) t (? list? cs) (? list? vss))
     (define tb (dtable-of schema t))
     (for ([c cs]) (dcol-pos tb c))
     (unless (= (length cs) (length (remove-duplicates cs))) (refuse "~a: a column listed twice" t))
     (define idc (identity-col tb))
     (define draw? (and idc (not (member idc cs))))
     (define n0 (hash-ref db (cons 'identity t) 0))
     (define coerced
       (for/list ([vs vss] [k (in-naturals 1)])
         (unless (and (list? vs) (= (length vs) (length cs))) (refuse "~a: row ~s does not match ~s" t vs cs))
         (for/list ([c (dtable-cols tb)])
           (define i (index-of cs (dcol-name c)))
           (define d (assoc (dcol-name c) (dtable-defaults tb)))
           (dml-coerce c (cond [i (list-ref vs i)]
                               [(not d) 'null]
                               [(eq? (cdr d) 'identity) (+ n0 k)]
                               [(eq? (cdr d) 'db-clock) (or clock (refuse "db-clock outside a transaction"))]
                               [else (match (cdr d)
                                       [(list (app op-sym 'lit) (? string? s)) s]
                                       [x (refuse "~a.~a: unknown default ~s" t (dcol-name c) x)])])))))
     (define good (for/list ([r coerced] #:when (null? (errs-of r))) (map cdr r)))
     (finish tb (append (hash-ref db t '()) good) good (append-map errs-of coerced)
             (list 'ok (length good) (if (and draw? (pair? vss)) (add1 n0) 'null))
             (if draw? (hash-set db (cons 'identity t) (+ n0 (length vss))) db))]
    [(list* (app op-sym (and kind (or 'update 'update-dirty))) t (list (app op-sym 'where) pred)
            (list* (app op-sym 'assign) as) more)
     (define tb (dtable-of schema t))
     (define (pairs xs what)
       (for/list ([a xs])
         (match a
           [(list (? string? c) e)
            (when (or (member c (dtable-primary tb)) (ormap (lambda (u) (member c (cdr u))) (dtable-uniques tb))
                      (referenced? schema t c))
              (refuse "~a: update of key or referenced column ~a" t c))
            (cons (dcol-pos tb c) e)]
           [_ (refuse "~a: bad ~a ~s" t what a)])))
     (define asg (pairs as "assign"))
     (define tch (match more
                   ['() '()]
                   [(list (list* (app op-sym 'touch) ts)) (pairs ts "touch")]
                   [_ (refuse "~a: bad update clauses ~s" t more)]))
     (unless (= (length (append asg tch)) (length (remove-duplicates (map car (append asg tch)))))
       (refuse "~a: a column written twice" t))
     (for ([p tch])
       (unless (match (cdr p) ['null #t] [(? exact-integer?) #t] [(list (app op-sym 'lit) (? string?)) #t]
                 [(list (app op-sym 'db-clock)) #t] [_ #f])
         (refuse "~a: touch value ~s is not row-independent" t (cdr p)))
       (define c (dml-coerce (list-ref (dtable-cols tb) (car p)) (dml-eval tb (cdr p) '() clock)))
       (when (eq? (car c) 'err) (refuse "~a: touch value ~s fails as ~s" t (cdr p) (cdr c))))
     (define (cells ps r)
       (for/list ([p ps])
         (cons (car p) (dml-coerce (list-ref (dtable-cols tb) (car p)) (dml-eval tb (cdr p) r clock)))))
     (define old (hash-ref db t '()))
     ;; per row: #f when not selected, else (errors new-row)
     (define new
       (for/list ([r old])
         (and (dml-where D tb pred r)
              (let* ([a (cells asg r)]
                     [h (cells tch r)]
                     [dirty? (or (eq? kind 'update)
                                 (for/or ([x a]) (not (equal? (cdr x) (cons 'ok (list-ref r (car x)))))))]
                     [ws (if dirty? (append a h) '())])
                (list (append (errs-of (map cdr a)) (errs-of (map cdr h)))
                      (for/list ([v r] [i (in-naturals)])
                        (let ([w (assv i ws)]) (if w (cddr w) v))))))))
     (define ok-new (for/list ([n new]) (and n (null? (car n)) (cadr n))))
     (finish tb
             (for/list ([r old] [n ok-new]) (or n r))
             (filter values ok-new)
             (append-map car (filter values new))
             (list 'ok (for/sum ([r old] [n ok-new]) (if (and n (not (equal? n r))) 1 0)) 'null)
             db)]
    [_ (refuse "unknown DML statement ~s" stmt)]))

;; the database `db` with the identity counters of `from` (a rollback keeps the draw)
(define (keep-counters from db)
  (for/fold ([d db]) ([(k v) (in-hash from)] #:when (pair? k)) (hash-set d k v)))

;; after a load with explicit ids: each counter is the table's greatest id, or 0 (PG's setval)
(define (q-identity-sync schema db)
  (for/fold ([d db]) ([tb schema] #:when (identity-col tb))
    (define i (dcol-pos tb (identity-col tb)))
    (hash-set d (cons 'identity (dtable-name tb))
              (apply max 0 (for/list ([r (hash-ref db (dtable-name tb) '())]) (list-ref r i))))))

;; prog: ((fail|continue STMT) ...) -> (values trace outcome db'): trace is (ok affected last-id) or
;; (err . S) per executed statement; outcome 'commit, or (rollback i) with i the statement that
;; failed the op. Statements are numbered from `first`; statement i reads db_clock (db-clock i).
;; q-tx is q-tx-locks' lock-free projection.
(define (q-tx D schema db prog #:first [first 1])
  (define-values (trace outcome post _held) (q-tx-locks D schema db prog #:first first))
  (values trace outcome post))

;; Locks (G2-40′; G2-DAG-PG row G2-40′; A2 as retargeted by E-6). A template is
;; (name id lo hi wait-ms): id an int4 template id (distinct per template), [lo, hi] the declared
;; int4 range of its parameter, wait-ms >= 1 the bounded wait. The key is (id . param): scope one
;; database, never a hash of a name. (lock name param) is a value, never SqlErr: 1 when this session
;; holds the key already (counted re-entry) or no other session holds it; 0 when another session
;; holds it (busy: nothing aborts, the transaction goes on). NULL stays in the type
;; ((option (int 0 1)), DSL-KERNEL) and no step produces it on the target. A lock lives to the end
;; of the outermost transaction: an op savepoint's release or rollback-to keeps every count; COMMIT
;; and ROLLBACK free them all, so after the outermost end no lock is held. Other sessions are an
;; environment input, `elsewhere`: the (name param) keys they hold for the whole transaction.
;; Op savepoints: (savepoint), (release), (rollback-to) nest; rollback-to restores the database
;; of its savepoint but keeps the identity counters (G2-39′: a draw is never rolled back); a `fail`
;; statement inside one is refused (not modelled).
(define (int4? x) (and (exact-integer? x) (<= (- (expt 2 31)) x (sub1 (expt 2 31)))))

(define (lock-key tpls name p)
  (match (assoc name tpls)
    [(list _ (? int4? id) (? int4? lo) (? int4? hi) (? exact-positive-integer? w))
     (unless (and (exact-integer? p) (<= lo p hi))
       (refuse "lock ~a: parameter ~s outside its declared range [~a, ~a]" name p lo hi))
     (cons id p)]
    [_ (refuse "lock ~a: no template (name int4-id int4-lo int4-hi wait-ms>=1)" name)]))

;; -> (values trace outcome db' held): trace per executed step ((ok affected last-id) or 'ok for an
;; op savepoint step, (err . S), (lock 0|1)), held the lock counts (a hash key -> n) after each
;; executed step. Steps are numbered from `first`; a statement at step i reads (db-clock i).
(define (q-tx-locks D schema db prog #:templates [tpls '()] #:elsewhere [busy '()] #:first [first 1])
  (define ids (map cadr tpls))
  (unless (= (length ids) (length (remove-duplicates ids))) (refuse "two lock templates share an id"))
  (define others (for/list ([b busy]) (lock-key tpls (car b) (cadr b))))
  (let loop ([ss prog] [i first] [cur db] [sps '()] [held (hash)] [trace '()] [hs '()])
    (define (next r db2 sps2 held2) (loop (cdr ss) (add1 i) db2 sps2 held2 (cons r trace) (cons held2 hs)))
    (match ss
      ['() (unless (null? sps) (refuse "~a op savepoint(s) left open" (length sps)))
           (values (reverse trace) 'commit cur (reverse hs))]
      [(cons (list (app op-sym 'lock) name p) _)
       (define k (lock-key tpls name p))
       (define got (if (or (positive? (hash-ref held k 0)) (not (member k others))) 1 0))
       (next (list 'lock got) cur sps (if (= got 1) (hash-update held k add1 0) held))]
      [(cons (list (app op-sym 'savepoint)) _) (next 'ok cur (cons cur sps) held)]
      [(cons (list (app op-sym (and e (or 'release 'rollback-to)))) _)
       (when (null? sps) (refuse "~a without an open op savepoint" e))
       (next 'ok (if (eq? e 'release) cur (keep-counters cur (car sps))) (cdr sps) held)]
      [(cons (list (app op-sym (and mode (or 'fail 'continue))) stmt) _)
       (when (and (eq? mode 'fail) (pair? sps)) (refuse "a fail statement inside an op savepoint"))
       (match stmt
         [(list (app op-sym 'insert) t (? list? cs) _)
          (define idc (identity-col (dtable-of schema t)))
          (when (and idc (member idc cs)) (refuse "~a: explicit ~a in a transaction (the identity is drawn)" t idc))]
         [_ (void)])
       (define-values (r post) (q-dml D schema cur stmt #:clock (list 'db-clock i)))
       (cond [(eq? (car r) 'ok) (next r post sps held)]
             [(eq? mode 'continue) (next r post sps held)]
             [else (values (reverse (cons r trace)) (list 'rollback i) (keep-counters post db)
                           (reverse (cons held hs)))])]
      [_ (refuse "malformed transaction step ~s" (car ss))])))

;; ---------------------------------------------------------------------------
;; Order, limit and keyset (G2-24′; G2-DAG-PG row G2-24′, G2-DESIGN §3.2, §3.4, G2-LANGUAGE §8.3)
;; ---------------------------------------------------------------------------
;; Only at the top of a query (q-rules order-top), each over an order the checker proves total
;; (q-rules order-total: a derived NOT NULL unique key among the keys):
;;   (order-by ((col asc|desc [nulls_low|nulls_high]) ...) rel)
;;   (limit n (order-by keys rel))                 n an int literal or int param, >= 0
;;   (keyset keys (after|before p ...) n probe rel) one cursor param per key, probe 0 or 1
;; A key compares by le_c at its column type (int; plain text in code point order; a collated text
;; by q-coll's order; an enum by declaration index) and key_c for a tie; NULL is lowest unless the
;; key says nulls_high (G2-LANGUAGE §8.3). Rank of a live row = the multiplicity of the live rows
;; strictly before it. order-by keeps every row; limit n keeps the rows of rank < n; keyset keeps
;; the rows strictly after (after) or before (before) the cursor and, among them, those of rank <
;; n + probe in its scan order: the order for after, the reversed order for before, so a backward
;; page comes out in reversed order, probe row last (the page envelope reverses it, G2-34). A NULL
;; cursor value on a NOT NULL key is refused (ERR-10 rejects it at decode). Rows come out by rank
;; where the ranks are concrete (Q-conc; the order is observable there only), else in input order
;; (Q-sym, whose results are bags). The concrete ranks are computed by a stable sort, which is the
;; same count when the order is total.
(define (order-spec keys cols)
  (for/list ([k keys])
    (match k
      [(list* (? string? c) (app op-sym (and d (or 'asc 'desc))) more)
       (define-values (i col) (col-index-and-spec cols c))
       (define nulls (match more ['() 'nulls_low] [(list (app op-sym (and n (or 'nulls_low 'nulls_high)))) n]
                       [_ (error 'q-interp "invalid order key ~s" k)]))
       ;; (index type desc? null-first?): NULL sorts first iff it is lowest and the key ascends
       (list i (q-col-type col) (eq? d 'desc) (eq? (eq? nulls 'nulls_low) (eq? d 'asc)))]
      [_ (error 'q-interp "invalid order key ~s" k)])))

(define (reverse-spec spec) (for/list ([k spec]) (list (first k) (second k) (not (third k)) (not (fourth k)))))

;; t1 strictly before t2 (whole tuples) in the order spec: a D-bool
(define (order-before? D spec t1 t2)
  (let loop ([ks spec])
    (if (null? ks)
        #f
        (match-let* ([(list i ty desc? nf?) (car ks)] [a (list-ref t1 i)] [b (list-ref t2 i)]
                     [an (sql-null? a)] [bn (sql-null? b)])
          (define lt (if (|| an bn) (if an (&& (! bn) nf?) (! nf?))
                         (! ((qdom-le D) (if desc? a b) (if desc? b a) ty))))
          (define eq (if (|| an bn) (&& an bn) ((qdom-key= D) a b ty)))
          (|| lt (&& eq (loop (cdr ks))))))))

;; SQL's row comparison, by its definition: OR_j (a_1 = b_1 AND ... a_{j-1} = b_{j-1} AND a_j op b_j)
(define (row-expand o as bs)
  (define op (if (eq? o 'row<) '< '>))
  (let loop ([as as] [bs bs])
    (define last (list op (car as) (car bs)))
    (if (null? (cdr as)) last
        (list 'or last (list 'and (list '= (car as) (car bs)) (loop (cdr as) (cdr bs)))))))

(define (ranked D spec rows cut)
  (define (before? a b) (order-before? D spec (krow-tuple a) (krow-tuple b)))
  (define ranks
    (if (concrete? (for/list ([r rows]) (cons (krow-mult r) (krow-tuple r))))
        (let ([pos (for/fold ([acc (hasheq)] [prev #f] [n 0] #:result acc)
                             ([r (sort (filter (lambda (r) (> (krow-mult r) 0)) rows) before?)])
                     (values (hash-set acc r (if (and prev (not (before? prev r))) (hash-ref acc prev) n))
                             r (+ n (krow-mult r))))])
          (for/list ([r rows]) (hash-ref pos r 0)))
        (for/list ([r rows])
          (for/fold ([acc 0]) ([o rows] #:unless (eq? o r))
            (+ acc (if (&& (> (krow-mult o) 0) (before? o r)) (krow-mult o) 0))))))
  (define kept
    (for/list ([r rows] [k ranks])
      (krow (krow-tuple r) (if cut (if (< k cut) (min (krow-mult r) (- cut k)) 0) (krow-mult r)))))
  (if (concrete? ranks) (map car (sort (map cons kept ranks) < #:key cdr)) kept))

(define (order-top D q params-env go)
  (define (num n)
    (define v (match n [(? exact-integer?) n]
                [(list (app op-sym 'param) name _) (hash-ref params-env (if (symbol? name) (symbol->string name) name))]))
    (when (and (concrete? v) (or (not (exact-integer? v)) (negative? v))) (error 'q-interp "limit ~s is not an int >= 0" v))
    v)
  (match q
    [(list (app op-sym 'order-by) keys rel)
     (define-values (rows cols) (go rel))
     (values (ranked D (order-spec keys cols) rows #f) cols)]
    [(list (app op-sym 'limit) n (list (app op-sym 'order-by) keys rel))
     (define-values (rows cols) (go rel))
     (values (ranked D (order-spec keys cols) rows (num n)) cols)]
    [(list (app op-sym 'keyset) keys (list (app op-sym (and side (or 'after 'before))) cur ...) n probe rel)
     (define-values (rows cols) (go rel))
     (define spec (order-spec keys cols))
     (define ct (make-list (length cols) 'null))
     (define c (for/fold ([t ct]) ([k spec] [p cur])
                 (define v (hash-ref params-env (let ([nm (cadr p)]) (if (symbol? nm) (symbol->string nm) nm))))
                 (when (and (sql-null? v) (q-col-not-null? (list-ref cols (first k))))
                   (error 'q-interp "keyset: a NULL cursor value on NOT NULL key ~a" (q-col-name (list-ref cols (first k)))))
                 (list-set t (first k) v)))
     (define scan (if (eq? side 'after) spec (reverse-spec spec)))
     (define past (for/list ([r rows]) (krow (krow-tuple r) (if (order-before? D scan c (krow-tuple r)) (krow-mult r) 0))))
     (values (ranked D scan past (+ (num n) probe)) cols)]
    [_ (go q)]))

(module+ test
  (require rackunit)
  (define sch (list (dtable "t" (list (dcol "id" '(int 32 #f) #f #f)) '("id") '() '() '())))
  (define tpls '(("seq" 1 0 100 200) ("other" 3 -5 5 200)))
  (define (run prog [busy '()]) (call-with-values (lambda () (q-tx-locks #f sch (hash) prog #:templates tpls #:elsewhere busy)) list))
  ;; busy -> 0, a value; the next statement runs; a free key and another template's same param -> 1
  (match-define (list tr oc db hs) (run '((lock "seq" 7) (fail (insert "t" ("id") (("1")))) (lock "other" 1) (lock "seq" 1)) '(("seq" 7) ("other" 2))))
  (check-equal? tr '((lock 0) (ok 1 null) (lock 1) (lock 1)))
  (check-equal? oc 'commit)
  (check-equal? (hash-ref (last hs) (cons 1 1)) 1)
  (check-false (hash-ref (car hs) (cons 1 7) #f))
  ;; counted re-entry, and op savepoints keep the lock (release and rollback-to); rollback-to restores data
  (match-define (list tr2 _ db2 hs2)
    (run '((savepoint) (lock "seq" 8) (lock "seq" 8) (release) (savepoint) (lock "seq" 9)
           (continue (insert "t" ("id") (("2")))) (rollback-to))))
  (check-equal? (hash-ref (list-ref hs2 3) (cons 1 8)) 2)
  (check-equal? (hash-ref (last hs2) (cons 1 9)) 1)
  (check-equal? (hash-ref db2 "t" '()) '())
  ;; refusals: range, template, ids, unbalanced savepoints, fail inside an op savepoint
  (check-exn #rx"outside its declared range" (lambda () (run '((lock "seq" 101)))))
  (check-exn #rx"outside its declared range" (lambda () (run '((lock "other" -6)))))
  (check-exn #rx"no template" (lambda () (run '((lock "nope" 1)))))
  (check-exn #rx"no template" (lambda () (q-tx-locks #f sch (hash) '((lock "z" 1)) #:templates '(("z" 4 0 1 0)))))
  (check-exn #rx"no template" (lambda () (q-tx-locks #f sch (hash) '((lock "z" 1)) #:templates `(("z" ,(expt 2 31) 0 1 5)))))
  (check-exn #rx"share an id" (lambda () (q-tx-locks #f sch (hash) '() #:templates '(("a" 1 0 1 5) ("b" 1 0 1 5)))))
  (check-exn #rx"left open" (lambda () (run '((savepoint)))))
  (check-exn #rx"without an open" (lambda () (run '((release)))))
  (check-exn #rx"inside an op savepoint" (lambda () (run '((savepoint) (fail (insert "t" ("id") (("3")))) (release)))))
  ;; a failing statement ends the op: the trace stops there, the database is the original
  (match-define (list tr3 oc3 db3 _) (run '((lock "seq" 5) (fail (insert "t" ("id") (("1") ("1")))) (lock "seq" 6))))
  (check-equal? tr3 '((lock 1) (err dup-key)))
  (check-equal? oc3 '(rollback 2))
  (check-equal? db3 (hash))
  ;; G2-39′ x G2-40′: rollback-to restores the rows but keeps the identity draw (PG's sequence is
  ;; not transactional); the next insert draws the following id
  (define isch (list (dtable "s" (list (dcol "id" '(int 32 #f) #f #f) (dcol "v" '(int 32 #f) #f #f))
                             '("id") '() '() '(("id" . identity)))))
  (define-values (itr ioc idb _ih)
    (q-tx-locks #f isch (hash) '((savepoint) (continue (insert "s" ("v") (("1")))) (rollback-to)
                                 (fail (insert "s" ("v") (("2")))))))
  (check-equal? itr '(ok (ok 1 1) ok (ok 1 2)))
  (check-equal? ioc 'commit)
  (check-equal? (hash-ref idb "s") '((2 2)))
  (check-equal? (hash-ref idb (cons 'identity "s")) 2))
