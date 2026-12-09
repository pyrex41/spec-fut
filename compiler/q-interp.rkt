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
;;   le_c        the order behind < <= > >= (int only today; the collation
;;               order from G2-22).
;;   contains_c  the restricted LIKE matcher. No Q-IR operator uses it before
;;               G2-26; both domains fill the slot with a procedure that fails.
;;   dedupe      DISTINCT and fixpoint dedupe, built on the domain's key_c:
;;               Q-sym keeps every row position (multiplicity 0 or 1), Q-conc
;;               keeps the first occurrence of each tuple and drops the rest.
;; Boolean connectives are the same 2-valued && || ! in both domains (Kleene 3VL
;; arrives with G2-20). `support-only?` is a mode of the Q-sym proofs (a
;; DISTINCT-topped query compared by support), not a domain parameter.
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
         q-interp)

(current-bitwidth #f)

;; fixpoint:  (linear? base-rows step dedupe) -> rows, where step : rows -> rows
;;            evaluates the recursive step with the CTE bound to its argument,
;;            dedupe : rows -> rows, and linear? says the step scans the CTE once.
;; key=:      (a b type) -> D-bool   key_c
;; le:        (a b type) -> D-bool   le_c, a <= b
;; contains:  contains_c (unused before G2-26)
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

(define (count-scans target q)
  (match q
    [(list (app op-sym 'scan) tbl) (if (equal? tbl target) 1 0)]
    [(list (app op-sym 'filter) _ rel) (count-scans target rel)]
    [(list (app op-sym 'project) _ rel) (count-scans target rel)]
    [(list (app op-sym 'distinct) rel) (count-scans target rel)]
    [(list (app op-sym 'group-sum) _ _ _ rel) (count-scans target rel)]
    [(list (app op-sym 'join) lhs rhs _) (+ (count-scans target lhs) (count-scans target rhs))]
    [(list (app op-sym 'union-all) lhs rhs) (+ (count-scans target lhs) (count-scans target rhs))]
    [(list (app op-sym 'fixpoint) name base step)
     (+ (count-scans target base) (if (equal? name target) 0 (count-scans target step)))]
    [_ 0]))

;; ---------------------------------------------------------------------------
;; The interpreter
;; ---------------------------------------------------------------------------

(define (all-and xs)
  (if (null? xs) #t (apply && xs)))

(define (tuple-key=? key= t1 t2 types)
  (all-and (for/list ([a t1] [b t2] [ty types]) (key= a b ty))))

(define (tuple-equal? D t1 t2 types)
  (tuple-key=? (qdom-key= D) t1 t2 types))

;; Predicate -> (values D-value type). The type is the left operand's, as the
;; typing in q-core.rkt requires both operands of = != < <= > >= to agree.
(define (eval-pred D expr params-env resolve-val)
  (define key= (qdom-key= D))
  (define le (qdom-le D))
  (define (binop a b f)
    (define-values (va ta) (eval-pred D a params-env resolve-val))
    (define-values (vb _tb) (eval-pred D b params-env resolve-val))
    (values (f va vb ta) 'bool))
  (match expr
    [(? boolean? b) (values b 'bool)]
    [(? exact-integer? n) (values n 'int)]
    [(list (app op-sym 'param) name type)
     (define n (if (symbol? name) (symbol->string name) name))
     (values (hash-ref params-env n) (parse-q-type type))]
    [(list (app op-sym 'not) a)
     (define-values (va _) (eval-pred D a params-env resolve-val))
     (values (! va) 'bool)]
    [(list (app op-sym 'and) a b) (binop a b (lambda (x y _t) (&& x y)))]
    [(list (app op-sym 'or) a b) (binop a b (lambda (x y _t) (|| x y)))]
    [(list (app op-sym '=) a b) (binop a b key=)]
    [(list (app op-sym '!=) a b) (binop a b (lambda (x y t) (! (key= x y t))))]
    [(list (app op-sym '<) a b) (binop a b (lambda (x y t) (! (le y x t))))]
    [(list (app op-sym '<=) a b) (binop a b le)]
    [(list (app op-sym '>) a b) (binop a b (lambda (x y t) (! (le x y t))))]
    [(list (app op-sym '>=) a b) (binop a b (lambda (x y t) (le y x t)))]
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
           (krow tup (if ok (krow-mult r) 0))))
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
      [(list (app op-sym 'join) lhs rhs on-pred)
       (define-values (lrows lcols) (go lhs cur-db cur-schema))
       (define-values (rrows rcols) (go rhs cur-db cur-schema))
       (define out-cols (join-output-cols lcols rcols))
       (define out
         (for*/list ([lr lrows] [rr rrows])
           (define lt (krow-tuple lr))
           (define rt (krow-tuple rr))
           (define-values (ok _)
             (eval-pred D on-pred params-env
                        (lambda (ref)
                          (define-values (side idx c) (resolve-join-col ref lcols rcols))
                          (values (list-ref (if (eq? side 'left) lt rt) idx)
                                  (q-col-type c)))))
           (define mult
             (if support-only?
                 (if (&& ok (> (krow-mult lr) 0) (> (krow-mult rr) 0)) 1 0)
                 (if ok (* (krow-mult lr) (krow-mult rr)) 0)))
           (krow (append lt rt) mult)))
       (values out out-cols)]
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
       (define out-rows
         (for/list ([ri rows] [i (in-naturals)])
           (define ki (extract-key (krow-tuple ri)))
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
           (krow (append ki (list total))
                 (if (&& (> mi 0) (! seen?)) 1 0))))
       (define sum-tags (if (col-has-tag? scol "pii") '("pii") '()))
       (values out-rows (append key-specs (list (q-col alias 'int #t sum-tags #f #f))))]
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
       (define all-rows
         ((qdom-fixpoint D) (= (count-scans name step) 1) brows step-of
                            (lambda (rows) (dedupe rows btypes))))
       (values (if support-only? all-rows (dedupe all-rows btypes)) bcols)]))
  (define-values (rows _cols) (go q db schema))
  rows)
