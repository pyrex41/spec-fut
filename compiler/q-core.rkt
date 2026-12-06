#lang rosette
(require racket/match
         racket/string
         racket/list
         racket/set
         rosette/solver/smt/z3
         "vc-scope.rkt"
         "diagnostics.rkt"
         "q-schema.rkt"
         (prefix-in store: "store-schema.rkt"))

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 15000)))

(provide (struct-out krow)
         concrete-q-ast?
         normalize-params
         infer-q-schema
         query-referenced-tables
         query-contains-fixpoint?
         query-contains-group-sum?
         eval-krel
         eval-q-concrete
         verify-q-equiv
         verify-tenant-noninterference
         render-sql-ddl
         render-sql-query)

(define q-hi (sub1 (expt 2 63)))
(define q-lo (- (expt 2 63)))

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

(define (normalize-params params)
  (unless (list? params)
    (error 'q-core "params must be a list of [name, type] pairs"))
  (define parsed
    (for/list ([p params])
      (match p
        [(list name type)
         (define n (if (symbol? name) (symbol->string name) name))
         (unless (valid-ident? n)
           (error 'q-core "invalid parameter name: ~s" name))
         (cons n (parse-q-type type))]
        [(? hash? h)
         (define name (hash-ref h 'name (lambda () (error 'q-core "param object missing name"))))
         (define type (hash-ref h 'type (lambda () (error 'q-core "param ~a missing type" name))))
         (unless (valid-ident? name)
           (error 'q-core "invalid parameter name: ~s" name))
         (cons name (parse-q-type type))]
        ;; Already-normalized pair (name . type), as returned by this function.
        ;; Accepting it makes normalization idempotent, so entry points that
        ;; normalize and then call infer-q-schema do not reject their own output.
        [(cons (? string? name) (? symbol? type))
         (unless (valid-ident? name)
           (error 'q-core "invalid parameter name: ~s" name))
         (cons name (parse-q-type type))]
        [_ (error 'q-core "invalid parameter declaration: ~s" p)])))
  (define names (map car parsed))
  (unless (= (length names) (length (remove-duplicates names)))
    (error 'q-core "duplicate parameter name in ~s" names))
  parsed)

(define (params-lookup norm-params name)
  (define p (assoc name norm-params))
  (unless p (error 'q-core "undeclared bind parameter: ~a" name))
  (cdr p))

;; ---------------------------------------------------------------------------
;; Column / Join-Column Resolution and Schema Inference
;; ---------------------------------------------------------------------------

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

(define (infer-expr-type expr norm-params resolve-col-type)
  (match expr
    [(? boolean?) 'bool]
    [(? exact-integer? n)
     (unless (<= q-lo n q-hi) (error 'q-core "integer literal out of 64-bit range: ~a" n))
     'int]
    [(list (app op-sym 'param) name type)
     (define n (if (symbol? name) (symbol->string name) name))
     (define t (parse-q-type type))
     (define declared (params-lookup norm-params n))
     (unless (eq? t declared)
       (error 'q-core "param ~a has type ~a, declared as ~a" n t declared))
     t]
    [(list (app op-sym 'not) a)
     (unless (eq? (infer-expr-type a norm-params resolve-col-type) 'bool)
       (error 'q-core "not expects bool operand: ~s" expr))
     'bool]
    [(list (app op-sym (or 'and 'or)) a b)
     (unless (and (eq? (infer-expr-type a norm-params resolve-col-type) 'bool)
                  (eq? (infer-expr-type b norm-params resolve-col-type) 'bool))
       (error 'q-core "boolean operator expects bool operands: ~s" expr))
     'bool]
    [(list (app op-sym (or '= '!=)) a b)
     (define ta (infer-expr-type a norm-params resolve-col-type))
     (define tb (infer-expr-type b norm-params resolve-col-type))
     (unless (eq? ta tb)
       (error 'q-core "equality type mismatch (~a vs ~a) in ~s" ta tb expr))
     'bool]
    [(list (app op-sym (or '< '<= '> '>=)) a b)
     (define ta (infer-expr-type a norm-params resolve-col-type))
     (define tb (infer-expr-type b norm-params resolve-col-type))
     (unless (and (eq? ta 'int) (eq? tb 'int))
       (error 'q-core "comparison operator expects int operands: ~s" expr))
     'bool]
    [ref (resolve-col-type ref)]))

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

(define (infer-q-schema q schema params)
  (assert-concrete-ast! q)
  (define norm-params (normalize-params params))
  (let infer ([node q] [sch schema])
    (match node
      [(list (app op-sym 'scan) tbl)
       (unless (string? tbl) (error 'q-core "scan expects table name string: ~s" node))
       (q-table-cols (schema-table sch tbl))]
      [(list (app op-sym 'filter) pred rel)
       (define cols (infer rel sch))
       (define pt
         (infer-expr-type pred norm-params
                          (lambda (ref)
                            (define-values (_ c) (resolve-single-col ref cols))
                            (q-col-type c))))
       (unless (eq? pt 'bool) (error 'q-core "filter predicate must be bool: ~s" pred))
       cols]
      [(list (app op-sym 'project) items rel)
       (unless (and (list? items) (pair? items))
         (error 'q-core "project requires non-empty column list: ~s" node))
       (define cols (infer rel sch))
       (define out-cols
         (for/list ([item items])
           (define-values (_ c) (parse-project-item item cols))
           c))
       (define out-names (map q-col-name out-cols))
       (unless (= (length out-names) (length (remove-duplicates out-names)))
         (error 'q-core "duplicate projected column names: ~s" out-names))
       out-cols]
      [(list (app op-sym 'join) lhs rhs on-pred)
       (define lcols (infer lhs sch))
       (define rcols (infer rhs sch))
       (define pt
         (infer-expr-type on-pred norm-params
                          (lambda (ref)
                            (define-values (_1 _2 c) (resolve-join-col ref lcols rcols))
                            (q-col-type c))))
       (unless (eq? pt 'bool) (error 'q-core "join predicate must be bool: ~s" on-pred))
       (join-output-cols lcols rcols)]
      [(list (app op-sym 'distinct) rel)
       (infer rel sch)]
      [(list (app op-sym 'group-sum) key-cols sum-col alias rel)
       (unless (and (list? key-cols) (pair? key-cols) (andmap string? key-cols))
         (error 'q-core "group-sum requires non-empty list of key column names: ~s" node))
       (unless (and (string? sum-col) (valid-ident? alias))
         (error 'q-core "invalid group-sum sum-col/alias: ~s" node))
       (unless (= (length key-cols) (length (remove-duplicates key-cols)))
         (error 'q-core "duplicate group-sum key columns: ~s" key-cols))
       (when (member alias key-cols)
         (error 'q-core "group-sum alias ~a collides with key columns" alias))
       (define cols (infer rel sch))
       (define kcols
         (for/list ([k key-cols])
           (define-values (_ c) (col-index-and-spec cols k))
           (struct-copy q-col c [check #f] [pk? #f])))
       (define-values (_ scol) (col-index-and-spec cols sum-col))
       (unless (eq? (q-col-type scol) 'int)
         (error 'q-core "group-sum sum column ~a must have type int" sum-col))
       (define sum-tags (if (col-has-tag? scol "pii") '("pii") '()))
       (append kcols (list (q-col alias 'int #t sum-tags #f #f)))]
      [(list (app op-sym 'union-all) lhs rhs)
       (define lcols (infer lhs sch))
       (define rcols (infer rhs sch))
       (unless (= (length lcols) (length rcols))
         (error 'q-core "union-all arity mismatch (~a vs ~a)" (length lcols) (length rcols)))
       (for/list ([lc lcols] [rc rcols])
         (unless (eq? (q-col-type lc) (q-col-type rc))
           (error 'q-core "union-all column type mismatch (~a vs ~a)" (q-col-type lc) (q-col-type rc)))
         (struct-copy q-col lc
                      [tags (remove-duplicates (append (q-col-tags lc) (q-col-tags rc)))]
                      [check #f]
                      [pk? #f]))]
      [(list (app op-sym 'fixpoint) name base step)
       (unless (valid-ident? name)
         (error 'q-core "invalid fixpoint CTE name: ~s" name))
       (when (hash-has-key? (q-schema-table-map sch) name)
         (error 'q-core "fixpoint name ~a shadows existing relation" name))
       (when (query-contains-group-sum? step)
         (error 'q-core "fixpoint step cannot contain non-monotone group-sum"))
       (define bcols (infer base sch))
       (define (merge-tags c1 c2)
         (unless (eq? (q-col-type c1) (q-col-type c2))
           (error 'q-core "fixpoint step column type mismatch (~a vs ~a)" (q-col-type c1) (q-col-type c2)))
         (struct-copy q-col c1
                      [tags (remove-duplicates (append (q-col-tags c1) (q-col-tags c2)))]
                      [check #f]
                      [pk? #f]))
       ;; Two passes reach tag fixpoint because there are only finite security tags.
       (define pass1-cols
         (let* ([ext1 (schema-extend sch (q-table name bcols))]
                [scols1 (infer step ext1)])
           (unless (= (length bcols) (length scols1))
             (error 'q-core "fixpoint step arity mismatch (~a vs ~a)" (length bcols) (length scols1)))
           (map merge-tags bcols scols1)))
       (let* ([ext2 (schema-extend sch (q-table name pass1-cols))]
              [scols2 (infer step ext2)])
         (map merge-tags pass1-cols scols2))]
      [_ (error 'q-core "unknown relational operator: ~s" node)])))

(define (query-referenced-tables q [bound (set)])
  (match q
    [(list (app op-sym 'scan) tbl)
     (if (set-member? bound tbl) (set) (set tbl))]
    [(list (app op-sym 'filter) _ rel) (query-referenced-tables rel bound)]
    [(list (app op-sym 'project) _ rel) (query-referenced-tables rel bound)]
    [(list (app op-sym 'distinct) rel) (query-referenced-tables rel bound)]
    [(list (app op-sym 'group-sum) _ _ _ rel) (query-referenced-tables rel bound)]
    [(list (app op-sym 'join) lhs rhs _)
     (set-union (query-referenced-tables lhs bound) (query-referenced-tables rhs bound))]
    [(list (app op-sym 'union-all) lhs rhs)
     (set-union (query-referenced-tables lhs bound) (query-referenced-tables rhs bound))]
    [(list (app op-sym 'fixpoint) name base step)
     (set-union (query-referenced-tables base bound)
                (query-referenced-tables step (set-add bound name)))]
    [_ (set)]))

(define (query-contains-fixpoint? q)
  (match q
    [(list (app op-sym 'fixpoint) _ _ _) #t]
    [(list (app op-sym 'filter) _ rel) (query-contains-fixpoint? rel)]
    [(list (app op-sym 'project) _ rel) (query-contains-fixpoint? rel)]
    [(list (app op-sym 'distinct) rel) (query-contains-fixpoint? rel)]
    [(list (app op-sym 'group-sum) _ _ _ rel) (query-contains-fixpoint? rel)]
    [(list (app op-sym 'join) lhs rhs _)
     (or (query-contains-fixpoint? lhs) (query-contains-fixpoint? rhs))]
    [(list (app op-sym 'union-all) lhs rhs)
     (or (query-contains-fixpoint? lhs) (query-contains-fixpoint? rhs))]
    [_ #f]))

(define (query-contains-group-sum? q)
  (match q
    [(list (app op-sym 'group-sum) _ _ _ _) #t]
    [(list (app op-sym 'filter) _ rel) (query-contains-group-sum? rel)]
    [(list (app op-sym 'project) _ rel) (query-contains-group-sum? rel)]
    [(list (app op-sym 'distinct) rel) (query-contains-group-sum? rel)]
    [(list (app op-sym 'join) lhs rhs _)
     (or (query-contains-group-sum? lhs) (query-contains-group-sum? rhs))]
    [(list (app op-sym 'union-all) lhs rhs)
     (or (query-contains-group-sum? lhs) (query-contains-group-sum? rhs))]
    [(list (app op-sym 'fixpoint) _ base step)
     (or (query-contains-group-sum? base) (query-contains-group-sum? step))]
    [_ #f]))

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
;; Symbolic K-Relation Evaluator
;; ---------------------------------------------------------------------------

(define (all-and xs)
  (if (null? xs) #t (apply && xs)))

(define (val-equal? a b type)
  (if (eq? type 'bool) (<=> a b) (= a b)))

(define (tuple-equal? t1 t2 types)
  (all-and (for/list ([a t1] [b t2] [ty types]) (val-equal? a b ty))))

(define (eval-pred-sym expr params-env resolve-val)
  (match expr
    [(? boolean? b) (values b 'bool)]
    [(? exact-integer? n) (values n 'int)]
    [(list (app op-sym 'param) name type)
     (define n (if (symbol? name) (symbol->string name) name))
     (values (hash-ref params-env n) (parse-q-type type))]
    [(list (app op-sym 'not) a)
     (define-values (va _) (eval-pred-sym a params-env resolve-val))
     (values (! va) 'bool)]
    [(list (app op-sym 'and) a b)
     (define-values (va _1) (eval-pred-sym a params-env resolve-val))
     (define-values (vb _2) (eval-pred-sym b params-env resolve-val))
     (values (&& va vb) 'bool)]
    [(list (app op-sym 'or) a b)
     (define-values (va _1) (eval-pred-sym a params-env resolve-val))
     (define-values (vb _2) (eval-pred-sym b params-env resolve-val))
     (values (|| va vb) 'bool)]
    [(list (app op-sym '=) a b)
     (define-values (va ta) (eval-pred-sym a params-env resolve-val))
     (define-values (vb _tb) (eval-pred-sym b params-env resolve-val))
     (values (val-equal? va vb ta) 'bool)]
    [(list (app op-sym '!=) a b)
     (define-values (va ta) (eval-pred-sym a params-env resolve-val))
     (define-values (vb _tb) (eval-pred-sym b params-env resolve-val))
     (values (! (val-equal? va vb ta)) 'bool)]
    [(list (app op-sym '<) a b)
     (define-values (va _1) (eval-pred-sym a params-env resolve-val))
     (define-values (vb _2) (eval-pred-sym b params-env resolve-val))
     (values (< va vb) 'bool)]
    [(list (app op-sym '<=) a b)
     (define-values (va _1) (eval-pred-sym a params-env resolve-val))
     (define-values (vb _2) (eval-pred-sym b params-env resolve-val))
     (values (<= va vb) 'bool)]
    [(list (app op-sym '>) a b)
     (define-values (va _1) (eval-pred-sym a params-env resolve-val))
     (define-values (vb _2) (eval-pred-sym b params-env resolve-val))
     (values (> va vb) 'bool)]
    [(list (app op-sym '>=) a b)
     (define-values (va _1) (eval-pred-sym a params-env resolve-val))
     (define-values (vb _2) (eval-pred-sym b params-env resolve-val))
     (values (>= va vb) 'bool)]
    [ref (resolve-val ref)]))

(define (krel-distinct rows types)
  (for/list ([ri rows] [i (in-naturals)])
    (define ti (krow-tuple ri))
    (define mi (krow-mult ri))
    (define seen?
      (for/fold ([acc #f]) ([j (in-range i)])
        (define rj (list-ref rows j))
        (|| acc (&& (> (krow-mult rj) 0)
                    (tuple-equal? (krow-tuple rj) ti types)))))
    (krow ti (if (&& (> mi 0) (! seen?)) 1 0))))

(define (eval-krel q db schema params-env #:depth [depth 3] #:support-only? [support-only? #f])
  (assert-concrete-ast! q)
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
             (eval-pred-sym pred params-env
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
             (eval-pred-sym on-pred params-env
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
           (values (krel-distinct rows (map q-col-type cols)) cols))]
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
                           (tuple-equal? (extract-key (krow-tuple rj)) ki key-types)))))
           (define total
             (for/fold ([acc 0]) ([rj rows])
               (define rj-key (extract-key (krow-tuple rj)))
               (+ acc (if (tuple-equal? rj-key ki key-types)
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
       (define linear? (= (count-scans name step) 1))
       (define all-rows
         (if linear?
             (let loop ([k 0] [delta brows] [acc brows])
               (if (>= k depth)
                   acc
                   (let-values ([(next-delta _sc) (go step (hash-set cur-db name delta) ext-schema)])
                     (loop (add1 k) next-delta (append acc next-delta)))))
             (let loop ([k 0] [acc (krel-distinct brows btypes)])
               (if (>= k depth)
                   acc
                   (let-values ([(step-rows _sc) (go step (hash-set cur-db name acc) ext-schema)])
                     (loop (add1 k) (krel-distinct (append brows step-rows) btypes)))))))
       (values (if support-only? all-rows (krel-distinct all-rows btypes)) bcols)]))
  (define-values (rows _cols) (go q db schema))
  rows)

;; ---------------------------------------------------------------------------
;; Symbolic Database Construction & Bag Equivalence Verification
;; ---------------------------------------------------------------------------

(define (col-check-constraint val check)
  (if (not check)
      #t
      (all-and
       (for/list ([(op bound) (in-hash check)])
         (case op
           [(min) (>= val bound)]
           [(max) (<= val bound)]
           [(gt) (> val bound)]
           [(lt) (< val bound)])))))

(define (make-symbolic-val type prefix)
  (define sym-name (string->symbol prefix))
  (case type
    [(int text) (constant sym-name integer?)]
    [(bool) (constant sym-name boolean?)]))

(define (make-symbolic-row tbl prefix)
  (define cols (q-table-cols tbl))
  (define vals
    (for/list ([c cols])
      (make-symbolic-val (q-col-type c) (format "~a_~a" prefix (q-col-name c)))))
  (define mult (constant (string->symbol (format "~a__mult" prefix)) integer?))
  (define range-conds
    (for/list ([v vals] [c cols] #:when (memq (q-col-type c) '(int text)))
      (<= q-lo v q-hi)))
  (define check-conds
    (for/list ([v vals] [c cols] #:when (q-col-check c))
      (col-check-constraint v (q-col-check c))))
  (define domain-cond
    (&& (>= mult 0)
        (=> (> mult 0) (all-and (append range-conds check-conds)))))
  (values (krow vals mult) (cons mult vals) domain-cond))

(define (make-symbolic-db schema tables bound tag)
  (define all-vars '())
  (define all-conds '())
  (define db
    (for/hash ([tname (in-list (sort (set->list tables) string<?))])
      (define tbl (schema-table schema tname))
      (define rows
        (for/list ([i (in-range bound)])
          (define-values (row vars cond)
            (make-symbolic-row tbl (format "~a_~a_r~a" tag tname i)))
          (set! all-vars (append vars all-vars))
          (set! all-conds (cons cond all-conds))
          row))
      (values tname rows)))
  (values db all-vars (all-and all-conds)))

(define (make-symbolic-params norm-params)
  (define vars '())
  (define conds '())
  (define env
    (for/hash ([p norm-params])
      (define name (car p))
      (define type (cdr p))
      (define v (make-symbolic-val type (format "param_~a" name)))
      (set! vars (cons v vars))
      (when (memq type '(int text))
        (set! conds (cons (<= q-lo v q-hi) conds)))
      (values name v)))
  (values env vars (all-and conds)))

(define (sum-mult rows target types)
  (for/fold ([acc 0]) ([r rows])
    (+ acc (if (tuple-equal? (krow-tuple r) target types) (krow-mult r) 0))))

(define (in-support? rows target types)
  (for/fold ([acc #f]) ([r rows])
    (|| acc (&& (> (krow-mult r) 0) (tuple-equal? (krow-tuple r) target types)))))

(define (krel-bag-equal-prop r1 r2 types #:support-only? [support-only? #f])
  (if support-only?
      (&& (all-and (for/list ([row r1])
                     (=> (> (krow-mult row) 0)
                         (in-support? r2 (krow-tuple row) types))))
          (all-and (for/list ([row r2])
                     (=> (> (krow-mult row) 0)
                         (in-support? r1 (krow-tuple row) types)))))
      (&& (all-and (for/list ([row r1])
                     (=> (> (krow-mult row) 0)
                         (= (sum-mult r1 (krow-tuple row) types)
                            (sum-mult r2 (krow-tuple row) types)))))
          (all-and (for/list ([row r2])
                     (=> (> (krow-mult row) 0)
                         (= (sum-mult r1 (krow-tuple row) types)
                            (sum-mult r2 (krow-tuple row) types))))))))

(define (format-model-val v type)
  (case type
    [(text) (format "text_~a" v)]
    [else v]))

(define (extract-db-model db schema sol)
  (for/hasheq ([tname (sort (hash-keys db) string<?)])
    (define tbl (schema-table schema tname))
    (define cols (q-table-cols tbl))
    (define live-rows
      (filter-map
       (lambda (r)
         (define m (evaluate (krow-mult r) sol))
         (and (> m 0)
              (let ([base (for/hasheq ([v (krow-tuple r)] [c cols])
                            (values (string->symbol (q-col-name c))
                                    (format-model-val (evaluate v sol) (q-col-type c))))])
                (hash-set base '_mult m))))
       (hash-ref db tname)))
    (values (string->symbol tname) live-rows)))

(define (extract-params-model norm-params params-env sol)
  (for/hasheq ([p norm-params])
    (define name (car p))
    (define type (cdr p))
    (values (string->symbol name)
            (format-model-val (evaluate (hash-ref params-env name) sol) type))))

(define (top-distinct? q)
  (match q
    [(list (app op-sym 'distinct) _) #t]
    [_ #f]))

(define (verify-q-equiv spec-q opt-q schema params
                        #:bound [bound #f]
                        #:depth [depth 3])
  (assert-concrete-ast! spec-q)
  (assert-concrete-ast! opt-q)
  (define norm-params (normalize-params params))
  (define spec-cols (infer-q-schema spec-q schema norm-params))
  (define opt-cols (infer-q-schema opt-q schema norm-params))
  (unless (and (= (length spec-cols) (length opt-cols))
               (andmap (lambda (a b)
                         (and (equal? (q-col-name a) (q-col-name b))
                              (eq? (q-col-type a) (q-col-type b))))
                       spec-cols opt-cols))
    (parameterize ([current-stage "query-equiv"]
                   [current-rule "schema-match"]
                   [current-expr (~s opt-q)])
      (raise-diagnostic "optimized query output schema does not match specification")))
  (define has-fp? (or (query-contains-fixpoint? spec-q) (query-contains-fixpoint? opt-q)))
  (define M (or bound (if has-fp? 2 3)))
  (define support-only?
    (and (top-distinct? spec-q)
         (top-distinct? opt-q)
         (not (query-contains-group-sum? spec-q))
         (not (query-contains-group-sum? opt-q))))
  (define tables (set-union (query-referenced-tables spec-q) (query-referenced-tables opt-q)))
  (define-values (db db-vars db-cond) (make-symbolic-db schema tables M "eq"))
  (define-values (params-env p-vars p-cond) (make-symbolic-params norm-params))
  (define types (map q-col-type spec-cols))
  (define result
    (fresh-vc
     (let* ([r-spec (eval-krel spec-q db schema params-env #:depth depth #:support-only? support-only?)]
            [r-opt (eval-krel opt-q db schema params-env #:depth depth #:support-only? support-only?)]
            [equiv (krel-bag-equal-prop r-spec r-opt types #:support-only? support-only?)])
       (verify (assert (=> (&& db-cond p-cond) equiv))))))
  (unless (unsat? result)
    (define model
      (if (sat? result)
          (let ([full (complete-solution result (append db-vars p-vars))])
            (hasheq 'params (extract-params-model norm-params params-env full)
                    'tables (extract-db-model db schema full)))
          (hash)))
    (parameterize ([current-stage "query-equiv"]
                   [current-rule "bag-equivalence"]
                   [current-expr (~s opt-q)])
      (raise-diagnostic "optimized query is not bag-equivalent to specification" model)))
  #t)

(define (verify-tenant-noninterference q schema params
                                       #:bound [bound #f]
                                       #:depth [depth 3])
  (assert-concrete-ast! q)
  (define norm-params (normalize-params params))
  (define out-cols (infer-q-schema q schema norm-params))
  (define tenant-param (assoc "tenant_id" norm-params))
  (unless (and tenant-param (eq? (cdr tenant-param) 'int))
    (parameterize ([current-stage "query-sequent"]
                   [current-rule "tenant-isolation"]
                   [current-expr (~s q)])
      (raise-diagnostic "tenant-scoped query must declare int bind parameter tenant_id")))
  (define has-fp? (query-contains-fixpoint? q))
  (define M (or bound (if has-fp? 2 3)))
  (define m-in (max 1 (sub1 M)))
  (define m-out 1)
  (define support-only?
    (and (top-distinct? q)
         (not (query-contains-group-sum? q))))
  (define tables (query-referenced-tables q))
  (define-values (params-env p-vars p-cond) (make-symbolic-params norm-params))
  (define ctx-tenant (hash-ref params-env "tenant_id"))
  (define all-vars p-vars)
  (define all-conds (list p-cond))
  (define db1 (make-hash))
  (define db2 (make-hash))
  (for ([tname (sort (set->list tables) string<?)])
    (define tbl (schema-table schema tname))
    (define tcol (table-tenant-col tbl))
    (cond
      [tcol
       (define tidx (table-col-index tbl (q-col-name tcol)))
       (define shared-rows
         (for/list ([i (in-range m-in)])
           (define-values (row vars cond) (make-symbolic-row tbl (format "sh_~a_r~a" tname i)))
           (set! all-vars (append vars all-vars))
           (set! all-conds (cons (&& cond (= (list-ref (krow-tuple row) tidx) ctx-tenant)) all-conds))
           row))
       (define out1-rows
         (for/list ([i (in-range m-out)])
           (define-values (row vars cond) (make-symbolic-row tbl (format "o1_~a_r~a" tname i)))
           (set! all-vars (append vars all-vars))
           (set! all-conds (cons (&& cond (! (= (list-ref (krow-tuple row) tidx) ctx-tenant))) all-conds))
           row))
       (define out2-rows
         (for/list ([i (in-range m-out)])
           (define-values (row vars cond) (make-symbolic-row tbl (format "o2_~a_r~a" tname i)))
           (set! all-vars (append vars all-vars))
           (set! all-conds (cons (&& cond (! (= (list-ref (krow-tuple row) tidx) ctx-tenant))) all-conds))
           row))
       (hash-set! db1 tname (append shared-rows out1-rows))
       (hash-set! db2 tname (append shared-rows out2-rows))]
      [else
       (define rows1
         (for/list ([i (in-range M)])
           (define-values (row vars cond) (make-symbolic-row tbl (format "u1_~a_r~a" tname i)))
           (set! all-vars (append vars all-vars))
           (set! all-conds (cons cond all-conds))
           row))
       (define rows2
         (for/list ([i (in-range M)])
           (define-values (row vars cond) (make-symbolic-row tbl (format "u2_~a_r~a" tname i)))
           (set! all-vars (append vars all-vars))
           (set! all-conds (cons cond all-conds))
           row))
       (hash-set! db1 tname rows1)
       (hash-set! db2 tname rows2)]))
  (define db1-im (for/hash ([(k v) (in-hash db1)]) (values k v)))
  (define db2-im (for/hash ([(k v) (in-hash db2)]) (values k v)))
  (define types (map q-col-type out-cols))
  (define premise (all-and all-conds))
  (define result
    (fresh-vc
     (let* ([r1 (eval-krel q db1-im schema params-env #:depth depth #:support-only? support-only?)]
            [r2 (eval-krel q db2-im schema params-env #:depth depth #:support-only? support-only?)]
            [equiv (krel-bag-equal-prop r1 r2 types #:support-only? support-only?)])
       (verify (assert (=> premise equiv))))))
  (unless (unsat? result)
    (define model
      (if (sat? result)
          (let* ([full (complete-solution result all-vars)]
                 [m-db1 (extract-db-model db1-im schema full)]
                 [m-db2 (extract-db-model db2-im schema full)]
                 [leaking
                  (for/list ([tname (sort (set->list tables) string<?)]
                             #:unless (equal? (hash-ref m-db1 (string->symbol tname))
                                              (hash-ref m-db2 (string->symbol tname))))
                    tname)])
            (hasheq 'params (extract-params-model norm-params params-env full)
                    'db1 m-db1
                    'db2 m-db2
                    'leaking_tables leaking))
          (hash)))
    (parameterize ([current-stage "query-sequent"]
                   [current-rule "tenant-isolation"]
                   [current-expr (~s q)])
      (raise-diagnostic "query violates semantic tenant non-interference" model)))
  #t)

;; ---------------------------------------------------------------------------
;; Concrete Reference Evaluator (Differential Oracle)
;; ---------------------------------------------------------------------------

(define (eval-pred-concrete expr params-map resolve-val)
  (match expr
    [(? boolean? b) b]
    [(? exact-integer? n) n]
    [(list (app op-sym 'param) name _type)
     (define n (if (symbol? name) (symbol->string name) name))
     (hash-ref params-map n)]
    [(list (app op-sym 'not) a) (not (eval-pred-concrete a params-map resolve-val))]
    [(list (app op-sym 'and) a b)
     (and (eval-pred-concrete a params-map resolve-val)
          (eval-pred-concrete b params-map resolve-val))]
    [(list (app op-sym 'or) a b)
     (or (eval-pred-concrete a params-map resolve-val)
         (eval-pred-concrete b params-map resolve-val))]
    [(list (app op-sym '=) a b)
     (equal? (eval-pred-concrete a params-map resolve-val)
             (eval-pred-concrete b params-map resolve-val))]
    [(list (app op-sym '!=) a b)
     (not (equal? (eval-pred-concrete a params-map resolve-val)
                  (eval-pred-concrete b params-map resolve-val)))]
    [(list (app op-sym '<) a b)
     (< (eval-pred-concrete a params-map resolve-val)
        (eval-pred-concrete b params-map resolve-val))]
    [(list (app op-sym '<=) a b)
     (<= (eval-pred-concrete a params-map resolve-val)
         (eval-pred-concrete b params-map resolve-val))]
    [(list (app op-sym '>) a b)
     (> (eval-pred-concrete a params-map resolve-val)
        (eval-pred-concrete b params-map resolve-val))]
    [(list (app op-sym '>=) a b)
     (>= (eval-pred-concrete a params-map resolve-val)
         (eval-pred-concrete b params-map resolve-val))]
    [ref (resolve-val ref)]))

(define (eval-q-concrete q db schema params-map)
  (assert-concrete-ast! q)
  (define (go node cur-db cur-schema)
    (match node
      [(list (app op-sym 'scan) tbl)
       (values (hash-ref cur-db tbl '()) (q-table-cols (schema-table cur-schema tbl)))]
      [(list (app op-sym 'filter) pred rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (values
        (filter (lambda (tup)
                  (eval-pred-concrete pred params-map
                                      (lambda (ref)
                                        (define-values (idx _) (resolve-single-col ref cols))
                                        (list-ref tup idx))))
                rows)
        cols)]
      [(list (app op-sym 'project) items rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (define specs (for/list ([it items])
                       (define-values (idx c) (parse-project-item it cols))
                       (cons idx c)))
       (define idxs (map car specs))
       (values (for/list ([tup rows]) (for/list ([i idxs]) (list-ref tup i)))
               (map cdr specs))]
      [(list (app op-sym 'join) lhs rhs on-pred)
       (define-values (lrows lcols) (go lhs cur-db cur-schema))
       (define-values (rrows rcols) (go rhs cur-db cur-schema))
       (define out-cols (join-output-cols lcols rcols))
       (define out
         (for*/list ([lt lrows] [rt rrows]
                     #:when (eval-pred-concrete on-pred params-map
                                                (lambda (ref)
                                                  (define-values (side idx _) (resolve-join-col ref lcols rcols))
                                                  (list-ref (if (eq? side 'left) lt rt) idx))))
           (append lt rt)))
       (values out out-cols)]
      [(list (app op-sym 'distinct) rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (values (remove-duplicates rows) cols)]
      [(list (app op-sym 'group-sum) key-cols sum-col alias rel)
       (define-values (rows cols) (go rel cur-db cur-schema))
       (define key-info
         (for/list ([k key-cols])
           (define-values (idx c) (col-index-and-spec cols k))
           (cons idx (struct-copy q-col c [check #f] [pk? #f]))))
       (define key-idxs (map car key-info))
       (define key-specs (map cdr key-info))
       (define-values (sum-idx scol) (col-index-and-spec cols sum-col))
       (define groups (make-hash))
       (define order '())
       (for ([tup rows])
         (define k (for/list ([i key-idxs]) (list-ref tup i)))
         (unless (hash-has-key? groups k)
           (set! order (cons k order)))
         (hash-update! groups k (lambda (old) (+ old (list-ref tup sum-idx))) 0))
       (define out-rows
         (for/list ([k (reverse order)])
           (append k (list (hash-ref groups k)))))
       (define sum-tags (if (col-has-tag? scol "pii") '("pii") '()))
       (values out-rows (append key-specs (list (q-col alias 'int #t sum-tags #f #f))))]
      [(list (app op-sym 'union-all) lhs rhs)
       (define-values (lrows lcols) (go lhs cur-db cur-schema))
       (define-values (rrows _rcols) (go rhs cur-db cur-schema))
       (values (append lrows rrows) lcols)]
      [(list (app op-sym 'fixpoint) name base step)
       (define-values (brows bcols) (go base cur-db cur-schema))
       (define ext-schema (schema-extend cur-schema (q-table name bcols)))
       (define init-set (list->set brows))
       (define final-set
         (let loop ([cur init-set])
           (define-values (srows _sc) (go step (hash-set cur-db name (set->list cur)) ext-schema))
           (define next (set-union cur (list->set srows)))
           (if (= (set-count next) (set-count cur))
               cur
               (loop next))))
       (values (set->list final-set) bcols)]))
  (define-values (rows _cols) (go q db schema))
  rows)

;; ---------------------------------------------------------------------------
;; Trusted SQL Rendering (Only q-core.rkt renders SQL)
;; ---------------------------------------------------------------------------

(define (sql-type-name type dialect)
  (case dialect
    [(pg) (case type [(int) "BIGINT"] [(bool) "BOOLEAN"] [(text) "TEXT"])]
    [(sqlite) (case type [(int) "INTEGER"] [(bool) "INTEGER"] [(text) "TEXT"])]
    [else (error 'q-core "unsupported SQL dialect: ~s" dialect)]))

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

(define (render-sql-ddl schema dialect)
  (unless (memq dialect '(pg sqlite))
    (error 'q-core "unsupported SQL dialect: ~s" dialect))
  (define table-ddls
    (for/list ([tbl (q-schema-tables schema)])
      (define tname (q-table-name tbl))
      (unless (valid-ident? tname) (error 'q-core "invalid table name: ~s" tname))
      (define col-defs
        (for/list ([c (q-table-cols tbl)])
          (define cname (q-col-name c))
          (unless (valid-ident? cname) (error 'q-core "invalid column name: ~s" cname))
          (string-append
           "  " cname " " (sql-type-name (q-col-type c) dialect)
           " NOT NULL"
           (if (q-col-pk? c) " PRIMARY KEY" "")
           (if (and (eq? dialect 'sqlite) (eq? (q-col-type c) 'bool))
               (format " CHECK (~a IN (0, 1))" cname)
               "")
           (render-col-check cname (q-col-check c)))))
      (format "CREATE TABLE IF NOT EXISTS ~a (\n~a\n);\n"
              tname
              (string-join col-defs ",\n"))))
  (string-append
   (apply string-append table-ddls)
   (if (eq? dialect 'pg)
       (string-append "\n" store:schema)
       "")))

(define (render-param-token idx dialect)
  (case dialect
    [(pg) (format "$~a" idx)]
    [(sqlite) (format "?~a" idx)]))

(define (render-sql-lit v dialect)
  (cond
    [(exact-integer? v)
     (unless (<= q-lo v q-hi) (error 'q-core "integer literal out of range: ~a" v))
     (~a v)]
    [(boolean? v)
     (case dialect
       [(pg) (if v "TRUE" "FALSE")]
       [(sqlite) (if v "1" "0")])]
    [else (error 'q-core "runtime string literals must be bind parameters, got: ~s" v)]))

(define (render-sql-expr expr param-idx-map dialect resolve-sql-col)
  (match expr
    [(? boolean? b) (render-sql-lit b dialect)]
    [(? exact-integer? n) (render-sql-lit n dialect)]
    [(list (app op-sym 'param) name _type)
     (define n (if (symbol? name) (symbol->string name) name))
     (render-param-token (hash-ref param-idx-map n) dialect)]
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
  (unless (memq dialect '(pg sqlite))
    (error 'q-core "unsupported SQL dialect: ~s" dialect))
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

  (define (render-flat-join lhs rhs on-pred maybe-filter maybe-proj cur-schema)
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
    (values (format "SELECT ~a FROM ~a AS ~a INNER JOIN ~a AS ~a ON ~a~a"
                    select-list lsrc lalias rsrc ralias on-sql where-sql)
            final-cols))

  (define (render-node node cur-schema)
    (match node
      [(list (app op-sym 'scan) tbl)
       (define cols (q-table-cols (schema-table cur-schema tbl)))
       (values (format "SELECT ~a FROM ~a" (string-join (map q-col-name cols) ", ") tbl)
               cols)]
      ;; Flat join forms keep recursive CTE references directly in FROM/JOIN (no subquery).
      [(list (app op-sym 'project) items (list (app op-sym 'join) lhs rhs on-pred))
       (render-flat-join lhs rhs on-pred #f items cur-schema)]
      [(list (app op-sym 'project) items (list (app op-sym 'filter) fpred (list (app op-sym 'join) lhs rhs on-pred)))
       (render-flat-join lhs rhs on-pred fpred items cur-schema)]
      [(list (app op-sym 'filter) fpred (list (app op-sym 'join) lhs rhs on-pred))
       (render-flat-join lhs rhs on-pred fpred #f cur-schema)]
      [(list (app op-sym 'join) lhs rhs on-pred)
       (render-flat-join lhs rhs on-pred #f #f cur-schema)]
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
       (define sum-cast (if (eq? dialect 'pg) "BIGINT" "INTEGER"))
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
;; Unit Tests
;; ---------------------------------------------------------------------------

(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path schema-path "../specs/q-schema.json")
  (define s (load-q-schema schema-path))
  (define params '(("tenant_id" "int")))

  ;; 1. Equivalent filter split passes verify-q-equiv
  (define q-spec
    '(project ("id" "balance")
       (filter (and (= "tenant_id" (param "tenant_id" "int")) (= "frozen" 0))
               (scan "accounts"))))
  (define q-opt-ok
    '(project ("id" "balance")
       (filter (= "frozen" 0)
         (filter (= "tenant_id" (param "tenant_id" "int"))
                 (scan "accounts")))))
  (check-true (verify-q-equiv q-spec q-opt-ok s params))

  ;; 2. Dropping a valid predicate fails with concrete counterexample rows (mult > 0)
  (define q-opt-bad
    '(project ("id" "balance")
       (filter (= "tenant_id" (param "tenant_id" "int"))
               (scan "accounts"))))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "query-equiv")
          (let* ([m (hash-ref (exn:diagnostic-payload e) 'model)]
                 [accts (hash-ref (hash-ref m 'tables) 'accounts)])
            (and (pair? accts)
                 (andmap (lambda (r) (> (hash-ref r '_mult) 0)) accts)))))
   (lambda () (verify-q-equiv q-spec q-opt-bad s params)))

  ;; 3. Dropping distinct on a projection/join fails bag equivalence
  (define q-dist '(distinct (project ("tenant_id") (filter (= "tenant_id" (param "tenant_id" "int")) (scan "accounts")))))
  (define q-nodist '(project ("tenant_id") (filter (= "tenant_id" (param "tenant_id" "int")) (scan "accounts"))))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "query-equiv")))
   (lambda () (verify-q-equiv q-dist q-nodist s params)))

  ;; 4. Schema CHECK constraint makes redundant (balance >= 0) elimination provably equivalent
  (define q-redundant-check
    '(project ("id" "balance")
       (filter (and (= "tenant_id" (param "tenant_id" "int")) (>= "balance" 0))
               (scan "accounts"))))
  (check-true (verify-q-equiv q-redundant-check q-opt-bad s params))

  ;; 5. Concrete evaluator matches expected bag & group-sum semantics
  (define concrete-db
    (hash "accounts"
          (list (list 1 10 100 0 "a@t1.test")
                (list 2 10 250 1 "b@t1.test")
                (list 3 10 50 0 "c@t1.test")
                (list 4 20 999 0 "d@t2.test"))))
  (check-equal?
   (eval-q-concrete q-spec concrete-db s (hash "tenant_id" 10))
   (list (list 1 100) (list 3 50)))
  (define q-gsum
    '(group-sum ("tenant_id") "balance" "total_balance"
       (filter (= "tenant_id" (param "tenant_id" "int")) (scan "accounts"))))
  (check-equal?
   (eval-q-concrete q-gsum concrete-db s (hash "tenant_id" 10))
   (list (list 10 400)))

  ;; 6. SQL rendering uses positional parameters ($1 / ?1) and never interpolates strings
  (define pg-sql (render-sql-query q-spec s params 'pg))
  (define sq-sql (render-sql-query q-spec s params 'sqlite))
  (check-regexp-match #rx"\\$1" pg-sql)
  (check-regexp-match #rx"\\?1" sq-sql)
  (check-exn exn:fail? (lambda () (render-sql-query '(filter (= "owner_email" "a@b.c") (scan "accounts")) s '() 'pg)))

  ;; 7. Non-concrete AST is rejected by the trusted kernel
  (define-symbolic* sym-flag boolean?)
  (check-exn #rx"concrete query AST"
             (lambda () (infer-q-schema (list 'scan (if sym-flag "accounts" "transfers")) s '())))

  ;; 8. normalize-params is idempotent and still validates normalized pairs
  (define norm (normalize-params params))
  (check-equal? norm '(("tenant_id" . int)))
  (check-equal? (normalize-params norm) norm)
  (check-exn #rx"invalid parameter name" (lambda () (normalize-params '(("Bad" . int)))))
  (check-exn #rx"invalid column/parameter type" (lambda () (normalize-params '(("x" . float)))))
  (check-exn #rx"duplicate parameter name"
             (lambda () (normalize-params '(("tenant_id" . int) ("tenant_id" "int")))))
  ;; Entry points accept already-normalized params (q-compiler passes them).
  (check-true (verify-q-equiv q-spec q-opt-ok s norm))
  (check-regexp-match #rx"\\$1" (render-sql-query q-spec s norm 'pg))

  ;; 9. Column lookup returns the named columns (col-index-and-spec arity)
  (check-equal? (map q-col-name (infer-q-schema '(project ("id" "balance") (scan "accounts")) s params))
                '("id" "balance"))
  (check-exn #rx"unknown column: nope"
             (lambda () (infer-q-schema '(project ("nope") (scan "accounts")) s params))))
