#lang rosette
;; Online partial evaluator D-pe (G1-DESIGN §5). UNTRUSTED: translation
;; validation (kir-tv.rkt, G1-10) checks its output against the unpruned k-step,
;; so a bug here is caught, not trusted.
;;
;; D-pe is a third value domain for the single interpreter (kir-interp.rkt).
;; Running k-step under D-pe over the static clauses yields the residual program
;; mix(I, S); `specialize` is therefore a hand-written generating extension
;; (G1-DESIGN §5.6). There is no dispatch, guard or update logic in this module
;; (I3): it only implements lit / prim / if / oblige for residual code.
;;
;; Values. A D-pe value is a static host value (exact integer or boolean) or
;; (dyn name type), a residual variable of type i64 or bool. Arrays are kvecs of
;; such values (partially static, scalarized).
;;
;; prim   select with a static condition returns an arm; all-static arguments
;;        fold through prims.rkt (a fold leaving int64 is an internal error:
;;        verification already proved the range); select with equal arms returns
;;        the arm; otherwise a bind is emitted into the current block, reusing an
;;        equal bind from an enclosing block (scoped CSE, never hoisting).
;; if     a static condition runs one branch under the unchanged path. A dynamic
;;        condition runs each branch in a fresh block, flattens both results to
;;        scalar leaves (lists, kvecs, terms; shapes must agree), passes through
;;        leaves equal in both arms and joins the rest with one multi-output
;;        `if` bind. Binds stay inside the branch that created them, so
;;        arithmetic is never hoisted above its guard (G1-DESIGN §5.3, R4).
;; oblige obligations are erased, never forced (I4), and logged as
;;        (clause-id rule source-string); clause-id is the id k of the innermost
;;        positive path condition bound to (prim eq <selector param> (i64 k)),
;;        or #f outside any clause. G1-10 maps ids to transition names and checks
;;        erased (as names) is a subset of kir-verify's discharged manifest.
;;
;; Names (deterministic; the counter is reset by every `specialize` call):
;;   w<k>  parameter for input word k of the signature word layout (sig-in-words)
;;   v<n>  residual locals, numbered in creation order
;;   o<k>  output labels in shape-out (output word k; the validator's is o0)
;; The three namespaces are disjoint from each other and from the residual
;; grammar's reserved words, whatever names the signature uses.
;;
;; Driver: `specialize` builds the parameters from the signature, runs k-step
;; under D-pe over the LIVE clauses only (pruned ids get no dispatch arm, and tags
;; stay row indices), runs backward-liveness DCE (dead prim binds, dead `if`
;; outputs with their branch results, `if` binds with no live output), checks
;; residual-wf, and does the same for k-valid-state. Every parameter is kept: the
;; parameter list is the word layout (wf requires shape-in = params); unused
;; parameters are elided by the emitters. Tier-2 pruning is off (G1-DESIGN §13).
;;
;; Test hooks (M5, M6, G1-13 determinism control) are parameters defined here and
;; exported ONLY by the `test-hooks` submodule; no CLI flag or environment
;; variable reaches them.
(require racket/match racket/list
         (only-in "sequent.rkt" term term? term-sort term-value lo hi)
         "kir-sig.rkt" "kir-interp.rkt" "prims.rkt" "residual.rkt")
(provide specialize (struct-out pe-result))

;; step, valid: residual progs. erased: list of (clause-id rule source-string),
;; in the order the obligations were met.
(struct pe-result (step valid erased) #:transparent)

(struct dyn (name type) #:transparent)

;; ---- Test hooks (exported by the test-hooks submodule only) -------------------
(define swap-select-arms? (make-parameter #f))  ; M5: emitted select arms swapped
(define hoist-branch-binds? (make-parameter #f)) ; M6: branch binds moved to the parent block
(define keep-name-counter? (make-parameter #f))  ; determinism control: no counter reset
(define shared-counter (box 0))

(module+ test-hooks
  (provide swap-select-arms? hoist-branch-binds? keep-name-counter?))

;; ---- Values ------------------------------------------------------------------
(define (static? v) (or (exact-integer? v) (boolean? v)))

(define (leaf-type v)
  (cond [(dyn? v) (dyn-type v)]
        [(exact-integer? v) 'i64]
        [(boolean? v) 'bool]
        [else (error 'kir-pe "not a scalar value: ~s" v)]))

(define (atom v)
  (cond [(dyn? v) (dyn-name v)]
        [(exact-integer? v)
         (unless (<= lo v hi) (error 'kir-pe "internal: constant ~a outside int64" v))
         (i64 v)]
        [(boolean? v) (bool v)]
        [else (error 'kir-pe "not a scalar value: ~s" v)]))

(define (same-leaf? a b)
  (cond [(and (dyn? a) (dyn? b)) (eq? (dyn-name a) (dyn-name b))]
        [(or (dyn? a) (dyn? b)) #f]
        [else (equal? a b)]))

(define (sort->type s)
  (match s ['int 'i64] ['bool 'bool] [_ (error 'kir-pe "no residual type for sort ~s" s)]))

;; Walks two values of the same static shape, rebuilding it with (f a b) at
;; every scalar leaf pair. Fails closed on any shape difference.
(define (zip-shape a b f)
  (cond [(and (pair? a) (pair? b)) (cons (zip-shape (car a) (car b) f) (zip-shape (cdr a) (cdr b) f))]
        [(and (null? a) (null? b)) '()]
        [(and (kvec? a) (kvec? b))
         (unless (eq? (kvec-field a) (kvec-field b)) (error 'kir-pe "join: array fields differ"))
         (kvec (kvec-field a) (zip-shape (kvec-cells a) (kvec-cells b) f))]
        [(and (term? a) (term? b))
         (unless (eq? (term-sort a) (term-sort b)) (error 'kir-pe "join: sorts differ"))
         (term (term-sort a) (zip-shape (term-value a) (term-value b) f))]
        [(and (or (dyn? a) (static? a)) (or (dyn? b) (static? b))) (f a b)]
        [else (error 'kir-pe "join: branch shapes differ: ~s vs ~s" a b)]))

;; ---- Blocks under construction -------------------------------------------------
;; binds: reversed list of residual binds. memo: (op . atoms) -> dyn, for scoped
;; CSE (lookups only; never iterated, so output order does not depend on it).
(struct frame ([binds #:mutable] memo))
(define (new-frame) (frame '() (make-hash)))

;; ---- The domain ----------------------------------------------------------------
;; Returns the domain and accessors for the binds, the erased log and the
;; definition table of one specialization run.
(define (make-D-pe selector-name next-name!)
  (define frames (list (new-frame)))
  (define defs (make-hasheq)) ; name -> rhs, for clause-id recovery
  (define erased '())

  (define (emit! vars rhs)
    (set-frame-binds! (car frames) (cons (bind vars rhs) (frame-binds (car frames))))
    (for ([v vars]) (hash-set! defs (param-name v) rhs)))

  (define (lookup key)
    (for/or ([fr frames]) (hash-ref (frame-memo fr) key #f)))

  (define (emit-prim op args)
    (define atoms0 (map atom args))
    (define atoms (if (and (eq? op 'select) (swap-select-arms?))
                      (list (first atoms0) (third atoms0) (second atoms0))
                      atoms0))
    (define type (if (eq? op 'select) (leaf-type (second args)) (sort->type (prim-sort op))))
    (define key (cons op atoms))
    (or (lookup key)
        (let ([v (dyn (next-name!) type)])
          (emit! (list (param (dyn-name v) type)) (prim-rhs op atoms))
          (hash-set! (frame-memo (car frames)) key v)
          v)))

  (define (pe-prim op . args)
    (define e (prim-ref op))
    (unless (= (length args) (length (prim-entry-args e)))
      (error 'kir-pe "~a expects ~a arguments, got ~a" op (length (prim-entry-args e)) (length args)))
    (cond
      [(and (eq? op 'select) (boolean? (first args)))
       (if (first args) (second args) (third args))]
      [(andmap static? args)
       (define v (apply prim-apply op args))
       (define pre (prim-pre op))
       (when (and pre (not (pre v)))
         (error 'kir-pe "internal: folding ~a ~s leaves the int64 range" op args))
       v]
      [(and (eq? op 'select) (same-leaf? (second args) (third args))) (second args)]
      [else (emit-prim op args)]))

  ;; Runs thunk in a fresh block; -> (values result binds-in-order).
  (define (in-block thunk)
    (set! frames (cons (new-frame) frames))
    (define v (thunk))
    (define binds (reverse (frame-binds (car frames))))
    (set! frames (cdr frames))
    (values v binds))

  (define (pe-if path c then-k else-k)
    (cond
      [(boolean? c) (if c (then-k path) (else-k path))]
      [(and (dyn? c) (eq? (dyn-type c) 'bool))
       (define name (dyn-name c))
       (define-values (tv tbinds) (in-block (lambda () (then-k (cons (cons name #t) path)))))
       (define-values (ev ebinds) (in-block (lambda () (else-k (cons (cons name #f) path)))))
       (define joins '()) ; reversed (list var then-atom else-atom)
       (define result
         (zip-shape tv ev
                    (lambda (a b)
                      (if (same-leaf? a b)
                          a
                          (let ()
                             (define t (leaf-type a))
                             (unless (eq? t (leaf-type b))
                               (error 'kir-pe "join: leaf types differ: ~s vs ~s" a b))
                             (define v (dyn (next-name!) t))
                             (set! joins (cons (list v (atom a) (atom b)) joins))
                             v)))))
       (unless (null? joins)
         (define js (reverse joins))
         (define vars (for/list ([j js]) (param (dyn-name (first j)) (dyn-type (first j)))))
         (cond
           [(hoist-branch-binds?)
            (for ([bd (append tbinds ebinds)])
              (set-frame-binds! (car frames) (cons bd (frame-binds (car frames)))))
            (emit! vars (if-rhs name (block '() (map second js)) (block '() (map third js))))]
           [else
            (emit! vars (if-rhs name (block tbinds (map second js)) (block ebinds (map third js))))]))
       result]
      [else (error 'kir-pe "condition is not a boolean: ~s" c)]))

  ;; Innermost positive path condition of the form (eq <selector> (i64 k)).
  (define (clause-of path)
    (for/or ([entry path])
      (match (and (cdr entry) (hash-ref defs (car entry) #f))
        [(prim-rhs 'eq (list (== selector-name) (i64 k))) k]
        [_ #f])))

  (define (pe-oblige path prop source rule)
    (set! erased (cons (list (clause-of path) rule (~s source)) erased)))

  (values (dom (lambda (v) v) pe-prim pe-if pe-oblige)
          (lambda () (reverse (frame-binds (car frames))))
          (lambda () (reverse erased))))

;; ---- Dead-code elimination -----------------------------------------------------
;; -> (values block used), used: hasheq of every name the block reads.
(define (dce-block b)
  (define used (make-hasheq))
  (define (use! a) (when (symbol? a) (hash-set! used a #t)))
  (for-each use! (block-results b))
  (define kept
    (for/fold ([acc '()]) ([bd (reverse (block-binds b))])
      (match bd
        [(bind (list v) (prim-rhs op args))
         (cond [(hash-ref used (param-name v) #f) (for-each use! args) (cons bd acc)]
               [else acc])]
        [(bind vars (if-rhs c (block tb tr) (block eb er)))
         (define keep (for/list ([v vars]) (hash-ref used (param-name v) #f)))
         (cond
           [(not (ormap values keep)) acc]
           [else
            (define (pick xs) (for/list ([x xs] [k keep] #:when k) x))
            (define-values (then-b then-used) (dce-block (block tb (pick tr))))
            (define-values (else-b else-used) (dce-block (block eb (pick er))))
            (use! c)
            (for ([u (in-list (append (hash-keys then-used) (hash-keys else-used)))]) (use! u))
            (cons (bind (pick vars) (if-rhs c then-b else-b)) acc)])]
        [_ (error 'kir-pe "dce: unknown bind ~s" bd)])))
  (values (block kept (block-results b)) used))

;; ---- Driver --------------------------------------------------------------------
;; s: parsed signature. clauses: (id guard column ...) for every row (kir-verify).
;; live: the reachable ids. -> pe-result.
(define (specialize s clauses live)
  (for ([id live])
    (unless (memv id (map first clauses))
      (error 'kir-pe "live id ~s has no clause" id)))
  (define live-clauses (filter (lambda (c) (memv (first c) live)) clauses))
  (define counter (if (keep-name-counter?) shared-counter (box 0)))
  (define (next-name!)
    (set-box! counter (add1 (unbox counter)))
    (string->symbol (format "v~a" (unbox counter))))
  (define in-words (sig-in-words s))
  (define names (for/list ([k (in-range (length in-words))]) (string->symbol (format "w~a" k))))
  (define params (for/list ([x names]) (param x 'i64)))
  (define dyns (for/list ([x names]) (dyn x 'i64)))
  ;; Word layout: state fields flattened in signature order, selector, inputs.
  (define-values (field-cells tail-words)
    (for/fold ([acc '()] [ws dyns] #:result (values (reverse acc) ws)) ([f (sig-fields s)])
      (define-values (here later) (split-at ws (sig-field-len f)))
      (values (cons here acc) later)))
  (define selector (first tail-words))
  (define inputs (cdr tail-words))
  (define env (k-env s field-cells selector inputs))
  (define shape-in
    (tuple (append (for/list ([cells field-cells]) (tuple (map dyn-name cells)))
                   (map dyn-name (cons selector inputs)))))
  (define (finish name results shape-out run-binds)
    (define-values (body _) (dce-block (block (run-binds) (map atom results))))
    (residual-wf (prog name params shape-in shape-out body)))

  (define-values (D-step step-binds step-erased) (make-D-pe (dyn-name selector) next-name!))
  (define out (k-step D-step s live-clauses env '()))
  ;; The k state fields' cells, then the scalars: the tag and the O/E words (G2-16).
  (define-values (out-cells out-scalars) (split-at out (length (sig-fields s))))
  (define out-leaves (append (append* out-cells) out-scalars))
  (define out-labels (for/list ([k (in-range (length out-leaves))]) (string->symbol (format "o~a" k))))
  (define shape-out
    (let loop ([cells out-cells] [labels out-labels] [acc '()])
      (if (null? cells)
          (tuple (append (reverse acc) labels))
          (let-values ([(here later) (split-at labels (length (car cells)))])
            (loop (cdr cells) later (cons (tuple here) acc))))))
  (define step (finish 'step out-leaves shape-out step-binds))

  (define-values (D-valid valid-binds _erased) (make-D-pe (dyn-name selector) next-name!))
  (define ok (k-valid-state D-valid s env '()))
  (define valid (finish 'valid (list ok) 'o0 valid-binds))
  (pe-result step valid (step-erased)))

;; ---- Tests (neutral names; the 10k-corpus differential on the shipped specs is
;; in test-fixtures/pe-differential.rkt) --------------------------------------
(module+ test
  (require rackunit (submod ".." test-hooks) "kir-dom.rkt" "residual-eval.rkt" "test-fixtures/residual-reader.rkt")
  (current-bitwidth #f)
  (define (sig-of #:len [len 2])
    (parse-signature
     (hasheq 'accounts len
             'signature
             (hasheq 'state (list (hasheq 'name "xs" 'len len 'min 0 'max 100 'diag "x"
                                          'conserved (hasheq 'delta "qty"))
                                  (hasheq 'name "ys" 'len len 'min 0 'max 1 'diag "y"))
                     'selector (hasheq 'name "op")
                     'input (list (hasheq 'name "src") (hasheq 'name "qty"))
                     'output (hasheq 'tag (hasheq 'reject -1))
                     'contracts (hasheq 'keep 0 'grow 1))
             'transitions '())))
  (define s (sig-of))
  (define get-src '("get" "xs" "src"))
  ;; Elaborated clauses: binary `and`, one column per state field.
  (define clauses
    (list (list 0 '("and" ("<=" 0 "src") ("and" ("<=" "src" 1) ("<=" "qty" ("-" 100 ("get" "xs" "src")))))
                (list "set" "xs" "src" (list "+" get-src "qty")) "ys")
          (list 1 '("and" ("<=" 0 "src") ("and" ("<=" "src" 1) ("and" ("<=" "qty" ("get" "xs" "src"))
                                                                     ("=" ("get" "ys" "src") 0))))
                (list "set" "xs" "src" (list "-" get-src "qty")) "ys")
          (list 2 '("and" ("<=" 0 "src") ("<=" "src" 1)) "xs" '("set" "ys" "src" 1))
          (list 3 '("and" (">" "qty" 0) ("<=" ("+" 1 2) ("get" "xs" 0))) "xs" "ys")
          (list 4 '("and" (">" "qty" 0) (">" 0 "qty")) "xs" "ys"))) ; unsatisfiable guard
  (define all-ids '(0 1 2 3 4))
  (define live '(0 1 2 3))

  (define (frame-of xs ys op src qty) (append xs ys (list op src qty)))
  (define (ref-step cls xs ys op src qty)
    (define r (k-step D-conc s cls (k-env s (list xs ys) op (list src qty))))
    (append (first r) (second r) (list (third r))))
  (define (ref-valid xs ys op src qty)
    (k-valid-state D-conc s (k-env s (list xs ys) op (list src qty))))

  (define r (specialize s clauses live))
  (define step (pe-result-step r))
  (define valid (pe-result-valid r))
  (check-equal? (residual-wf step) step)
  (check-equal? (residual-wf valid) valid)

  ;; Concrete differential over a grid (states in and out of the domain,
  ;; selectors including pruned and unknown ids, indices in and out of range).
  (define grid
    (for*/list ([xs '((0 0) (5 100) (100 7) (-1 3) (101 0))]
                [ys '((0 0) (0 1) (1 1) (2 0))]
                [op '(0 1 2 3 4 7 -1)]
                [src '(-1 0 1 2)]
                [qty '(0 1 5 -3 95 100)])
      (list xs ys op src qty)))
  (define (divergence p cls)
    (for/first ([g grid] #:unless (equal? (eval-res p (apply frame-of g)) (apply ref-step cls g))) g))
  ;; Clause 4 is unsatisfiable, so pruning it does not change the result.
  (check-false (divergence step clauses) "eval-res(specialize) = k-step (unpruned)")
  (check-false (for/first ([g grid] #:unless (equal? (eval-res valid (apply frame-of g)) (list (apply ref-valid g)))) g)
               "eval-res(valid) = k-valid-state")

  ;; Symbolic equivalence with the unpruned k-step for all integer inputs (the
  ;; pruned clause's guard is unsatisfiable everywhere), and of the validator.
  (define-symbolic x0 x1 y0 y1 op src qty integer?)
  (define sym-args (list x0 x1 y0 y1 op src qty))
  (define in-int64 (apply && (for/list ([a sym-args]) (<= lo a hi))))
  (define sym-ref
    (let ([r (k-step D-sym/no-check s clauses (k-env s (list (list x0 x1) (list y0 y1)) op (list src qty)))])
      (append (first r) (second r) (list (third r)))))
  (check-true (unsat? (verify (assert (=> in-int64 (equal? (eval-res step sym-args) sym-ref))))))
  (check-true (unsat? (verify (assert (=> in-int64 (equal? (eval-res valid sym-args)
                                                          (list (k-valid-state D-sym/no-check s (k-env s (list (list x0 x1) (list y0 y1)) op (list src qty))))))))))

  ;; Shape of the residual.
  (define sx (prog->sexp step))
  (match-define (list 'prog 'step ps si so body) sx)
  (check-equal? ps (for/list ([k 7]) (list (string->symbol (format "w~a" k)) ': 'i64)))
  (check-equal? si '(tuple (tuple w0 w1) (tuple w2 w3) w4 w5 w6))
  (check-equal? so '(tuple (tuple o0 o1) (tuple o2 o3) o4))
  (check-equal? (list-ref (prog->sexp valid) 4) 'o0)
  (check-equal? (map car (list-ref (prog->sexp valid) 2)) '(w0 w1 w2 w3 w4 w5 w6))
  ;; Dispatch normal form: per live id in order, (eq w4 (i64 k)) then an `if`
  ;; whose else block continues the chain; the last else block has no binds and
  ;; returns the reject tag (state leaves equal in both arms pass through).
  (define (chain b)
    (match b
      [(list 'block (list (list 'bind (list (list c ': 'bool)) (list 'prim 'eq 'w4 (list 'i64 k)))
                          (list 'bind outs (list 'if c then-b else-b)))
             results)
       (cons k (chain else-b))]
      [(list 'block '() results) (list results)]))
  (check-equal? (chain body) (list 0 1 2 3 '((i64 -1))))
  ;; Binds stay in their branch: no arithmetic in the root block.
  (check-false (for/or ([bd (second body)]) (match bd [(list 'bind _ (list 'prim (or 'add 'sub) _ ...)) #t] [_ #f])))
  ;; Static folding: no prim has only literal arguments, and the literal index
  ;; read (get xs 0) is the parameter itself (no select over w0's index).
  (define (all-binds b)
    (match b
      [(list 'block binds _)
       (append* (for/list ([bd binds])
                  (match bd
                    [(list 'bind _ (list 'if _ t e)) (append (list bd) (all-binds t) (all-binds e))]
                    [_ (list bd)])))]))
  (define binds (all-binds body))
  (check-false (for/or ([bd binds])
                 (match bd [(list 'bind _ (list 'prim _ args ...)) (andmap pair? args)] [_ #f])))
  (check-not-false (member '(prim le (i64 3) w0) (map third binds)))
  ;; DCE: every bound variable is read somewhere (a result or an argument).
  (define (reads b)
    (match b
      [(list 'block binds results)
       (append (filter symbol? results)
               (append* (for/list ([bd binds])
                          (match bd
                            [(list 'bind _ (list 'if c t e)) (append (list c) (reads t) (reads e))]
                            [(list 'bind _ (list 'prim _ args ...)) (filter symbol? args)]))))]))
  (define read-set (reads body))
  (check-false (for*/first ([bd binds] [v (second bd)] #:unless (memq (first v) read-set)) v) "no dead binds")
  ;; Pruning: no dispatch arm for id 4; with id 4 live it gets one, tags unchanged.
  (check-false (member 4 (chain body)))
  (define r-all (specialize s clauses all-ids))
  (check-equal? (drop-right (chain (list-ref (prog->sexp (pe-result-step r-all)) 5)) 1) all-ids)
  (check-false (divergence (pe-result-step r-all) clauses))
  ;; The live set must name existing clauses.
  (check-exn #rx"live id 9 has no clause" (lambda () (specialize s clauses '(0 9))))

  ;; Determinism: two runs print identically; names restart at v1.
  (check-equal? (residual->string (pe-result-step (specialize s clauses live))) (residual->string step))
  (check-equal? (residual->string (pe-result-valid (specialize s clauses live))) (residual->string valid))
  (check-not-false (regexp-match? #rx"\\(v1 : bool\\)" (residual->string step)))
  (check-equal? (string->residual (residual->string step)) step)

  ;; Erased obligations: logged per clause id, never forced.
  (define erased (pe-result-erased r))
  (check-true (pair? erased))
  (check-equal? (remove-duplicates (map first erased)) '(0 1 2 3))
  (check-not-false (member (list 0 "array-index" (~s get-src)) erased))
  (check-not-false (member (list 0 "signed-range" (~s (list "+" get-src "qty"))) erased))
  (check-not-false (member (list 2 "array-value" (~s '("set" "ys" "src" 1))) erased))

  ;; Fail closed on a literal fold that leaves int64.
  (check-exn #rx"leaves the int64 range"
             (lambda () (specialize s (list (list 0 (list "<=" (list "+" hi 1) "qty") "xs" "ys")) '(0))))
  ;; Fail closed on an ill-shaped join (D-pe `if` used directly).
  (let-values ([(D _b _e) (make-D-pe 'w4 (let ([n 0]) (lambda () (set! n (add1 n)) (string->symbol (format "v~a" n)))))])
    (check-exn #rx"branch shapes differ"
               (lambda () ((dom-if D) '() (dyn 'w0 'bool) (lambda (p) '(1 2)) (lambda (p) 3)))))

  ;; ---- Test hooks ----
  ;; M5: swapped select arms change the residual and break the differential.
  (define swapped (parameterize ([swap-select-arms? #t]) (pe-result-step (specialize s clauses live))))
  (check-not-equal? (residual->string swapped) (residual->string step))
  (check-not-false (divergence swapped clauses) "swap-select-arms is caught by the differential")
  ;; M6: hoisting keeps the mathematical meaning (only TV2 sees it) but moves
  ;; arithmetic into the root block.
  (define hoisted (parameterize ([hoist-branch-binds? #t]) (pe-result-step (specialize s clauses live))))
  (check-false (divergence hoisted clauses))
  (check-not-false (for/or ([bd (second (list-ref (prog->sexp hoisted) 5))])
                     (match bd [(list 'bind _ (list 'prim (or 'add 'sub) _ ...)) #t] [_ #f])))
  ;; Determinism control: without the per-call counter reset, a second run
  ;; prints differently.
  (define (run-kept) (parameterize ([keep-name-counter? #t]) (residual->string (pe-result-step (specialize s clauses live)))))
  (check-not-equal? (run-kept) (run-kept))

  ;; A one-cell signature with no clauses: the residual returns the state and the
  ;; reject tag.
  (define s1 (sig-of #:len 1))
  (define r1 (specialize s1 '() '()))
  (check-equal? (eval-res (pe-result-step r1) '(7 1 0 0 0)) '(7 1 -1))
  (check-equal? (eval-res (pe-result-valid r1) '(7 1 0 0 0)) '(#t))
  (check-equal? (eval-res (pe-result-valid r1) '(7 2 0 0 0)) '(#f)))
