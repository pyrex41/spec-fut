#lang rosette
;; Residual IR (G1-DESIGN §6). Trusted: the closed G1 grammar, its well-formedness
;; checker, its semantics and a stable printer/reader. Exhaustive for G1:
;;   Prog  ::= (prog Name (Param ...) Shape Shape Block)
;;   Param ::= (x : T)          Shape ::= x | (tuple Shape ...)
;;   Block ::= (block (Bind ...) (Atom ...))
;;   Bind  ::= (bind ((x : T) ...) Rhs)
;;   Rhs   ::= (prim Op Atom ...) | (if Atom Block Block)
;;   Atom  ::= x | (i64 n) | (bool b)        T ::= i64 | bool
;;   Op    ::= add sub (i64 i64 -> i64) | eq ne gt le (i64 i64 -> bool)
;;           | select (bool A A -> A)
;; Op semantics live in the local table `apply-op` until prims.rkt (G1-05) exists.
(require racket/match racket/string (only-in "sequent.rkt" lo hi))
(provide (struct-out prog) (struct-out param) (struct-out tuple) (struct-out block)
         (struct-out bind) (struct-out prim-rhs) (struct-out if-rhs) (struct-out i64) (struct-out bool)
         residual-ops residual-wf eval-res shape-leaves
         prog->sexp sexp->prog residual->string string->residual)

(struct prog (name params shape-in shape-out body) #:transparent)
(struct param (name type) #:transparent)   ; params and bind targets
(struct tuple (items) #:transparent)       ; shapes; leaves are names
(struct block (binds results) #:transparent)
(struct bind (vars rhs) #:transparent)
(struct prim-rhs (op args) #:transparent)
(struct if-rhs (c then else) #:transparent)
(struct i64 (n) #:transparent)
(struct bool (b) #:transparent)

(define residual-ops '(add sub eq ne gt le select))
(define reserved '(prog block bind prim if tuple i64 bool))
(define (wf-fail fmt . args) (error 'residual-wf (apply format fmt args)))
(define (valid-name? x)
  (and (symbol? x) (regexp-match? #px"^[a-z][a-z0-9_]*$" (symbol->string x)) (not (memq x reserved))))

(define (shape-leaves s)
  (match s
    [(tuple (? list? items)) (append-map shape-leaves items)]
    [(? valid-name? x) (list x)]
    [_ (wf-fail "unknown-shape ~s" s)]))

;; Result sort of an op application; anything outside the table fails closed.
(define (op-sort op sorts)
  (match* (op sorts)
    [((or 'add 'sub) '(i64 i64)) 'i64]
    [((or 'eq 'ne 'gt 'le) '(i64 i64)) 'bool]
    [('select (list 'bool s s)) s]
    [((? (lambda (o) (memq o residual-ops))) _) (wf-fail "ill-sorted ~a ~s" op sorts)]
    [(_ _) (wf-fail "unknown-op ~s" op)]))

;; Single assignment over the whole program, use after def in lexical scope,
;; sorts, branch arity. Returns the program; raises on any violation.
(define (residual-wf p)
  (define defined (make-hasheq))
  (define (define-name! x t scope)
    (unless (valid-name? x) (wf-fail "bad-name ~s" x))
    (unless (memq t '(i64 bool)) (wf-fail "unknown-type ~s" t))
    (when (hash-ref defined x #f) (wf-fail "duplicate-def ~a" x))
    (hash-set! defined x t)
    (hash-set scope x t))
  (define (atom-sort a scope)
    (match a
      [(i64 n) (unless (and (exact-integer? n) (<= lo n hi)) (wf-fail "bad-i64 ~s" n)) 'i64]
      [(bool b) (unless (boolean? b) (wf-fail "bad-bool ~s" b)) 'bool]
      [(? symbol? x) (hash-ref scope x (lambda () (wf-fail "use-before-def ~a" x)))]
      [_ (wf-fail "unknown-atom ~s" a)]))
  (define (block-sorts b scope)
    (match b
      [(block (? list? binds) (? list? results))
       (define inner (for/fold ([s scope]) ([bd binds]) (bind-scope bd s)))
       (for/list ([a results]) (atom-sort a inner))]
      [_ (wf-fail "unknown-block ~s" b)]))
  (define (bind-scope bd scope)
    (match bd
      [(bind (list (param xs ts) ...) rhs)
       (define sorts
         (match rhs
           [(prim-rhs op (? list? args)) (list (op-sort op (for/list ([a args]) (atom-sort a scope))))]
           [(if-rhs c then else)
            (unless (eq? (atom-sort c scope) 'bool) (wf-fail "if-condition-not-bool ~s" c))
            (define then-sorts (block-sorts then scope))
            (define else-sorts (block-sorts else scope))
            (unless (= (length then-sorts) (length else-sorts)) (wf-fail "branch-arity ~a/~a" (length then-sorts) (length else-sorts)))
            (unless (equal? then-sorts else-sorts) (wf-fail "branch-sort ~s/~s" then-sorts else-sorts))
            then-sorts]
           [_ (wf-fail "unknown-rhs ~s" rhs)]))
       (unless (= (length sorts) (length xs)) (wf-fail "bind-arity ~a/~a" (length sorts) (length xs)))
       (unless (equal? sorts ts) (wf-fail "bind-sort ~s/~s" sorts ts))
       (for/fold ([s scope]) ([x xs] [t ts]) (define-name! x t s))]
      [_ (wf-fail "unknown-bind ~s" bd)]))
  (match p
    [(prog name (list (param xs ts) ...) shape-in shape-out body)
     (unless (valid-name? name) (wf-fail "bad-name ~s" name))
     (define scope (for/fold ([s (hasheq)]) ([x xs] [t ts]) (define-name! x t s)))
     (unless (equal? (shape-leaves shape-in) xs) (wf-fail "shape-in-mismatch ~s" shape-in))
     (define results (block-sorts body scope))
     (define outs (shape-leaves shape-out))
     (unless (= (length outs) (length (remove-duplicates outs))) (wf-fail "shape-out-duplicate ~s" shape-out))
     (unless (= (length outs) (length results)) (wf-fail "shape-out-arity ~s" shape-out))
     p]
    [_ (wf-fail "unknown-prog ~s" p)]))

;; Semantics. add/sub are mathematical integers (overflow freedom is TV2's job).
(define (apply-op op vs)
  (match* (op vs)
    [('add (list a b)) (+ a b)]
    [('sub (list a b)) (- a b)]
    [('eq (list a b)) (= a b)]
    [('ne (list a b)) (! (= a b))]
    [('gt (list a b)) (> a b)]
    [('le (list a b)) (<= a b)]
    [('select (list c a b)) (if c a b)]
    [(_ _) (error 'eval-res "unknown-op ~s" op)]))

(define (arg-ok? t v)
  (if (term? v)
      (eq? (type-of v) (if (eq? t 'i64) integer? boolean?))
      (if (eq? t 'i64) (and (exact-integer? v) (<= lo v hi)) (boolean? v))))

;; (eval-res p args) -> flat list of root results; args are concrete or symbolic.
;; wf runs first and concretely: under a symbolic `if`, Rosette would turn an error
;; inside a branch into an assertion instead of an exception.
(define (eval-res p args)
  (residual-wf p)
  (define params (prog-params p))
  (unless (= (length args) (length params)) (error 'eval-res "arity ~a/~a" (length args) (length params)))
  (for ([pm params] [v args])
    (unless (arg-ok? (param-type pm) v) (error 'eval-res "bad-arg ~a ~s" (param-name pm) v)))
  (eval-block (prog-body p) (for/fold ([e (hasheq)]) ([pm params] [v args]) (hash-set e (param-name pm) v))))

(define (eval-atom a env)
  (match a [(i64 n) n] [(bool b) b] [(? symbol? x) (hash-ref env x)]))

(define (eval-block b env)
  (define inner
    (for/fold ([e env]) ([bd (block-binds b)])
      (define vals
        (match (bind-rhs bd)
          [(prim-rhs op args) (list (apply-op op (for/list ([a args]) (eval-atom a e))))]
          [(if-rhs c then else) (if (eval-atom c e) (eval-block then e) (eval-block else e))]))
      (for/fold ([e e]) ([v (bind-vars bd)] [x vals]) (hash-set e (param-name v) x))))
  (for/list ([a (block-results b)]) (eval-atom a inner)))

;; Stable s-expression form and printer. Layout depends only on the tree.
(define (prog->sexp p)
  (define (typed v) (list (param-name v) ': (param-type v)))
  (define (shape s) (if (tuple? s) (cons 'tuple (map shape (tuple-items s))) s))
  (define (atom a) (match a [(i64 n) (list 'i64 n)] [(bool b) (list 'bool b)] [x x]))
  (define (blk b) (list 'block (map bnd (block-binds b)) (map atom (block-results b))))
  (define (bnd bd)
    (list 'bind (map typed (bind-vars bd))
          (match (bind-rhs bd)
            [(prim-rhs op args) (list* 'prim op (map atom args))]
            [(if-rhs c t e) (list 'if (atom c) (blk t) (blk e))])))
  (match-define (prog name params si so body) (residual-wf p))
  (list 'prog name (map typed params) (shape si) (shape so) (blk body)))

(define (sexp->prog s)
  (define (bad x) (wf-fail "unknown-node ~s" x))
  (define (typed x) (match x [(list n ': t) (param n t)] [_ (bad x)]))
  (define (shape x) (match x [(list 'tuple xs ...) (tuple (map shape xs))] [(? symbol?) x] [_ (bad x)]))
  (define (atom x) (match x [(list 'i64 n) (i64 n)] [(list 'bool b) (bool b)] [(? symbol?) x] [_ (bad x)]))
  (define (blk x) (match x [(list 'block (list bs ...) (list as ...)) (block (map bnd bs) (map atom as))] [_ (bad x)]))
  (define (rhs x)
    (match x
      [(list 'prim op as ...) (prim-rhs op (map atom as))]
      [(list 'if c t e) (if-rhs (atom c) (blk t) (blk e))]
      [_ (bad x)]))
  (define (bnd x) (match x [(list 'bind (list vs ...) r) (bind (map typed vs) (rhs r))] [_ (bad x)]))
  (match s
    [(list 'prog name (list ps ...) si so b) (residual-wf (prog name (map typed ps) (shape si) (shape so) (blk b)))]
    [_ (bad s)]))

(define (residual->string p)
  (define (pad n) (make-string n #\space))
  (define (blk b n)
    (match-define (list 'block binds results) b)
    (string-append "(block\n" (pad (+ n 2)) "("
                   (string-join (for/list ([bd binds]) (bnd bd (+ n 3))) (string-append "\n" (pad (+ n 3))))
                   ")\n" (pad (+ n 2)) (~s results) ")"))
  (define (bnd bd n)
    (match bd
      [(list 'bind vars (list 'if c t e))
       (format "(bind ~s (if ~s\n~a~a\n~a~a))" vars c (pad (+ n 2)) (blk t (+ n 2)) (pad (+ n 2)) (blk e (+ n 2)))]
      [_ (~s bd)]))
  (match-define (list 'prog name params si so body) (prog->sexp p))
  (format "(prog ~s\n  ~s\n  ~s\n  ~s\n  ~a)\n" name params si so (blk body 2)))

(define (string->residual str)
  (define in (open-input-string str))
  (define datum (parameterize ([read-accept-reader #f] [read-accept-lang #f]) (read in)))
  (unless (eof-object? (parameterize ([read-accept-reader #f] [read-accept-lang #f]) (read in)))
    (wf-fail "trailing-datum"))
  (sexp->prog datum))

(module+ test
  (require rackunit)
  (current-bitwidth #f)
  (define (p* name params si so body) (prog name params si so body))
  (define (ty x t) (param x t))
  ;; Hand-built step-like program: every op, both Rhs kinds, all atom kinds,
  ;; nested tuple shapes, a multi-output `if`, a nested `if` and an empty-bind block.
  (define step
    (p* 'step (list (ty 'b0 'i64) (ty 'b1 'i64) (ty 'f0 'bool) (ty 'e 'i64) (ty 'a 'i64))
        (tuple (list (tuple '(b0 b1)) 'f0 'e 'a)) (tuple (list (tuple '(o0 o1)) 'o2 'tag))
        (block
         (list (bind (list (ty 'c0 'bool)) (prim-rhs 'eq (list 'e (i64 0))))
               (bind (list (ty 'n0 'i64) (ty 'n1 'i64) (ty 'nf 'bool) (ty 'tg 'i64))
                     (if-rhs 'c0
                             (block (list (bind (list (ty 'g 'bool)) (prim-rhs 'le (list (i64 0) 'a)))
                                          (bind (list (ty 'm0 'i64) (ty 'm1 'i64))
                                                (if-rhs 'g
                                                        (block (list (bind (list (ty 's0 'i64)) (prim-rhs 'sub '(b0 a)))
                                                                     (bind (list (ty 's1 'i64)) (prim-rhs 'add '(b1 a))))
                                                               '(s0 s1))
                                                        (block '() '(b0 b1)))))
                                    (list 'm0 'm1 'f0 (i64 0)))
                             (block (list (bind (list (ty 'c1 'bool)) (prim-rhs 'ne (list 'e (i64 1))))
                                          (bind (list (ty 'c2 'bool)) (prim-rhs 'gt '(a b0)))
                                          (bind (list (ty 'fz 'bool)) (prim-rhs 'select (list 'c1 'f0 (bool #t))))
                                          (bind (list (ty 'tt 'i64)) (prim-rhs 'select (list 'c2 (i64 -1) (i64 1)))))
                                    (list 'b0 'b1 'fz 'tt)))))
         '(n0 n1 nf tg))))
  (define tiny
    (p* 'valid (list (ty 'x 'i64)) 'x 'ok
        (block (list (bind (list (ty 'v1 'bool)) (prim-rhs 'le (list (i64 0) 'x)))) (list 'v1))))
  (define examples (list step tiny))

  ;; wf accepts, and the examples cover every grammar node.
  (for ([p examples]) (check-equal? (residual-wf p) p))
  (define (types vs) (for/list ([v vs]) (if (eq? (param-type v) 'i64) 't-i64 't-bool)))
  (define (nodes p)
    (define (atom a) (match a [(i64 _) '(i64)] [(bool _) '(bool)] [_ '(var)]))
    (define (blk b) (append '(block) (append-map bnd (block-binds b)) (append-map atom (block-results b))))
    (define (bnd bd)
      (append '(bind) (types (bind-vars bd))
              (match (bind-rhs bd)
                [(prim-rhs op as) (append (list 'prim op) (append-map atom as))]
                [(if-rhs c t e) (append '(if) (atom c) (blk t) (blk e))])))
    (define (shape s) (if (tuple? s) (cons 'tuple (append-map shape (tuple-items s))) '(leaf)))
    (append '(prog) (types (prog-params p)) (shape (prog-shape-in p)) (shape (prog-shape-out p))
            (blk (prog-body p))))
  (check-equal? (sort (remove-duplicates (append-map nodes examples)) symbol<?)
                (sort (append residual-ops '(prog block bind prim if tuple leaf i64 bool var t-i64 t-bool)) symbol<?))

  ;; eval-res on concrete inputs.
  (check-equal? (eval-res step '(10 20 #f 0 3)) '(7 23 #f 0))
  (check-equal? (eval-res step '(10 20 #f 0 -3)) '(10 20 #f 0))
  (check-equal? (eval-res step '(10 20 #f 1 30)) '(10 20 #t -1))
  (check-equal? (eval-res step '(10 20 #f 2 3)) '(10 20 #f 1))
  (check-equal? (eval-res tiny '(-1)) '(#f))
  (check-exn #rx"bad-arg" (lambda () (eval-res tiny (list (add1 hi)))))
  (check-exn #rx"bad-arg" (lambda () (eval-res tiny '(#t))))
  (check-exn #rx"arity" (lambda () (eval-res tiny '())))

  ;; eval-res on symbolic inputs equals the hand-written semantics (unsat = equal).
  (define-symbolic b0 b1 e a integer?)
  (define-symbolic f0 boolean?)
  (define expected
    (if (= e 0)
        (if (<= 0 a) (list (- b0 a) (+ b1 a) f0 0) (list b0 b1 f0 0))
        (list b0 b1 (if (! (= e 1)) f0 #t) (if (> a b0) -1 1))))
  (check-true (unsat? (verify (assert (equal? (eval-res step (list b0 b1 f0 e a)) expected)))))
  (check-true (sat? (verify (assert (equal? (eval-res step (list b0 b1 f0 e a)) (list b0 b1 f0 0))))))
  (check-true (unsat? (verify (assert (equal? (eval-res tiny (list a)) (list (<= 0 a)))))))

  ;; Stable printer: pinned text for `tiny`, parse(print p) = p, print is a fixed point.
  (check-equal? (residual->string tiny)
                "(prog valid\n  ((x : i64))\n  x\n  ok\n  (block\n    ((bind ((v1 : bool)) (prim le (i64 0) x)))\n    (v1)))\n")
  (for ([p examples])
    (define s (residual->string p))
    (check-equal? (string->residual s) p)
    (check-equal? (residual->string (string->residual s)) s)
    (check-equal? (sexp->prog (prog->sexp p)) p))

  ;; Rejections (fail closed), each with a minimally different accepted twin.
  (define (one-bind rhs [vars (list (ty 'r 'i64))] [params (list (ty 'x 'i64) (ty 'c 'bool))])
    (p* 'f params (tuple (map param-name params)) (tuple (map param-name vars))
        (block (list (bind vars rhs)) (map param-name vars))))
  (define (rejects rx p) (check-exn rx (lambda () (residual-wf p))) (check-exn rx (lambda () (eval-res p '(1 #t)))))
  ;; use before def
  (check-not-exn (lambda () (residual-wf (one-bind (prim-rhs 'add '(x x))))))
  (rejects #rx"use-before-def y" (one-bind (prim-rhs 'add '(x y))))
  (rejects #rx"use-before-def r" (one-bind (prim-rhs 'add '(x r))))
  (rejects #rx"use-before-def v" ; a branch-local def does not escape its block
           (p* 'f (list (ty 'x 'i64) (ty 'c 'bool)) (tuple '(x c)) 'o
               (block (list (bind (list (ty 'r 'i64))
                                  (if-rhs 'c (block (list (bind (list (ty 'v 'i64)) (prim-rhs 'add '(x x)))) '(v))
                                          (block '() '(x)))))
                      '(v))))
  ;; duplicate def (bind/param, bind/bind across sibling branches, param/param)
  (rejects #rx"duplicate-def x" (one-bind (prim-rhs 'add '(x x)) (list (ty 'x 'i64))))
  (define (sibling y)
    (one-bind (if-rhs 'c (block (list (bind (list (ty 'v 'i64)) (prim-rhs 'add '(x x)))) '(v))
                      (block (list (bind (list (ty y 'i64)) (prim-rhs 'sub '(x x)))) (list y)))))
  (check-not-exn (lambda () (residual-wf (sibling 'w))))
  (rejects #rx"duplicate-def v" (sibling 'v))
  (check-exn #rx"duplicate-def x" (lambda () (residual-wf (one-bind (prim-rhs 'add '(x x)) (list (ty 'r 'i64)) (list (ty 'x 'i64) (ty 'x 'i64))))))
  ;; branch arity mismatch
  (define (branches then-results)
    (one-bind (if-rhs 'c (block '() then-results) (block '() '(x x))) (list (ty 'r 'i64) (ty 's 'i64))))
  (check-not-exn (lambda () (residual-wf (branches '(x x)))))
  (rejects #rx"branch-arity 1/2" (branches '(x)))
  (rejects #rx"branch-arity 3/2" (branches '(x x x)))
  (rejects #rx"branch-sort" (branches '(x c)))
  ;; unknown op and other unknown nodes
  (rejects #rx"unknown-op mul" (one-bind (prim-rhs 'mul '(x x))))
  (rejects #rx"unknown-op lt" (one-bind (prim-rhs 'lt '(x x)) (list (ty 'r 'bool))))
  (rejects #rx"unknown-op \"add\"" (one-bind (prim-rhs "add" '(x x))))
  (rejects #rx"unknown-rhs" (one-bind '(let x)))
  (rejects #rx"unknown-atom" (one-bind (prim-rhs 'add (list 'x 1))))
  (rejects #rx"bind-sort \\(i64\\)/\\(i32\\)" (one-bind (prim-rhs 'add '(x x)) (list (ty 'r 'i32))))
  (rejects #rx"unknown-type i32" (one-bind (prim-rhs 'add '(x x)) (list (ty 'r 'i64)) (list (ty 'x 'i32) (ty 'c 'bool))))
  (rejects #rx"unknown-block" (one-bind (if-rhs 'c '(x) (block '() '(x)))))
  (check-exn #rx"unknown-prog" (lambda () (residual-wf '(prog f () x x (block () ())))))
  (check-exn #rx"unknown-node" (lambda () (sexp->prog '(prog f ((x : i64)) x o (block ((bind ((r : i64)) (call add x x))) (r))))))
  (check-exn #rx"unknown-op mul" (lambda () (string->residual "(prog f ((x : i64)) x o (block ((bind ((r : i64)) (prim mul x x))) (r)))")))
  (check-exn #rx"trailing-datum" (lambda () (string->residual (string-append (residual->string tiny) " x"))))
  ;; sorts, arity, literals, names, shapes
  (rejects #rx"ill-sorted add" (one-bind (prim-rhs 'add '(x c))))
  (rejects #rx"ill-sorted add" (one-bind (prim-rhs 'add '(x))))
  (rejects #rx"ill-sorted eq" (one-bind (prim-rhs 'eq '(c c)) (list (ty 'r 'bool))))
  (rejects #rx"ill-sorted select" (one-bind (prim-rhs 'select (list 'c 'x (bool #f)))))
  (check-not-exn (lambda () (residual-wf (one-bind (prim-rhs 'select (list 'c 'x (i64 lo)))))))
  (rejects #rx"bind-sort" (one-bind (prim-rhs 'eq '(x x))))
  (rejects #rx"bind-arity 1/2" (one-bind (prim-rhs 'add '(x x)) (list (ty 'r 'i64) (ty 's 'i64))))
  (rejects #rx"if-condition-not-bool" (one-bind (if-rhs 'x (block '() '(x)) (block '() '(x)))))
  (rejects #rx"bad-i64" (one-bind (prim-rhs 'add (list 'x (i64 (add1 hi))))))
  (rejects #rx"bad-bool" (one-bind (prim-rhs 'select (list (bool 0) 'x 'x))))
  (rejects #rx"bad-name" (one-bind (prim-rhs 'add '(x x)) (list (ty 'block 'i64))))
  (rejects #rx"bad-name" (one-bind (prim-rhs 'add '(x x)) (list (ty 'Big 'i64))))
  (check-exn #rx"shape-in-mismatch"
             (lambda () (residual-wf (struct-copy prog (one-bind (prim-rhs 'add '(x x))) [shape-in (tuple '(c x))]))))
  (check-exn #rx"shape-out-arity"
             (lambda () (residual-wf (struct-copy prog (one-bind (prim-rhs 'add '(x x))) [shape-out (tuple '(o p))]))))
  (check-exn #rx"shape-out-duplicate"
             (lambda () (residual-wf (struct-copy prog (one-bind (prim-rhs 'add '(x x))) [shape-out (tuple '(o o))])))))
