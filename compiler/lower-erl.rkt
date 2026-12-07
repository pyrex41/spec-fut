#lang racket/base
;; Erlang lowering of the residual step program (G1-DESIGN §8.3, G1-11b).
;; Untrusted: the output is checked by `erlc -Werror` and by a replay of the
;; oracle corpus in the native check script. It imports residual.rkt only and has
;; no knowledge of any application: the dispatch recognizer keys on "a scalar
;; parameter compared with integer literals", never on a particular name.
;;
;; Dispatch normal form (the only accepted shape; anything else fails closed):
;;   root   = (block ((bind ((c : bool)) (prim eq p (i64 k)))
;;                    (bind (x ...) (if c B_then B_else)))
;;                   results)
;;   B_else = the same form again, or a block with no binds (the reject outputs).
;; p is one top-level scalar parameter of shape-in, the same at every level, and
;; every k is distinct. Each level becomes one clause whose head has the literal
;; k at p's position and whose body is B_then; the bind-free tail becomes a final
;; catch-all clause. The outputs of a level are composed by substitution: the
;; clause's outputs are the root results with each level's `if` outputs replaced
;; by B_then's results (B_else's for the next level), so values that pass through
;; every arm unchanged are just parameters.
;;
;; Per-clause liveness (Critic B4): erlc -Werror rejects a variable unused in its
;; clause, so liveness is computed for every clause body separately. A parameter
;; leaf unread by its clause is `_` in that head (a tuple whose leaves are all
;; unread is a single `_`), and binds or `if` outputs that the clause does not
;; read are dropped. The catch-all takes every top-level tuple parameter as one
;; plain variable when it needs it, and returns it whole where an output tuple is
;; that parameter unchanged (a wrong-size tuple then falls through to it).
;;
;; Names: residual names upcased (w3 -> W3, v12 -> V12; residual names match
;; [a-z][a-z0-9_]*, so these are valid Erlang variables and globally unique by
;; residual-wf's single assignment). Whole-tuple parameters of the catch-all are
;; Arg<i>, which an upcased residual name can never equal. Values leave a `case`
;; only through its result, so no variable is exported from or unsafe after one.
(require racket/match racket/list racket/string "residual.rkt")
(provide lower-erl)

(define (fail fmt . args) (error 'lower-erl (apply format fmt args)))

(define erlang-reserved
  '(after and andalso band begin bnot bor bsl bsr bxor case catch cond div else end fun
    if let maybe not of or orelse receive rem try when xor))

;; ---- Atoms, names and operators ------------------------------------------------
(define (var x) (string-upcase (symbol->string x)))
(define (whole-var i) (format "Arg~a" i))

(define (atom->erl a)
  (match a
    [(i64 n) (number->string n)]
    [(bool #t) "true"]
    [(bool #f) "false"]
    [(? symbol? x) (var x)]))

(define (binop op)
  (case op
    [(add) "+"]
    [(sub) "-"]
    [(eq) "=:="]
    [(ne) "=/="]
    [(gt) ">"]
    [(le)
     "=<"]
    [else (fail "unknown-op ~s" op)]))

(define (group atoms)
  (if (= (length atoms) 1)
      (atom->erl (car atoms))
      (format "{~a}" (string-join (map atom->erl atoms) ","))))

(define (ind n) (make-string n #\space))

;; ---- Per-clause liveness ---------------------------------------------------------
;; Backward liveness over one block: drops binds none of whose outputs is read,
;; and the unread outputs of a multi-output `if` together with their branch
;; results. -> (values kept-binds used), used: every name the kept code reads.
(define (live binds results)
  (define used (make-hasheq))
  (define (use! a) (when (symbol? a) (hash-set! used a #t)))
  (for-each use! results)
  (define kept
    (for/fold ([acc '()]) ([bd (reverse binds)])
      (match bd
        [(bind (list v) (prim-rhs _ args))
         (cond [(hash-ref used (param-name v) #f) (for-each use! args) (cons bd acc)]
               [else acc])]
        [(bind vars (if-rhs c (block tb tr) (block eb er)))
         (define keep (for/list ([v vars]) (hash-ref used (param-name v) #f)))
         (cond
           [(not (ormap values keep)) acc]
           [else
            (define (pick xs) (for/list ([x xs] [k keep] #:when k) x))
            (define-values (tb* t-used) (live tb (pick tr)))
            (define-values (eb* e-used) (live eb (pick er)))
            (use! c)
            (for ([u (in-list (append (hash-keys t-used) (hash-keys e-used)))]) (use! u))
            (cons (bind (pick vars) (if-rhs c (block tb* (pick tr)) (block eb* (pick er)))) acc)])]
        [_ (fail "unknown-bind ~s" bd)])))
  (values kept used))

(define (bound-names binds)
  (append*
   (for/list ([bd binds])
     (append (map param-name (bind-vars bd))
             (match (bind-rhs bd)
               [(if-rhs _ (block tb _) (block eb _)) (append (bound-names tb) (bound-names eb))]
               [_ '()])))))

(define (subst-binds f binds)
  (for/list ([bd binds])
    (match bd
      [(bind vs (prim-rhs op args)) (bind vs (prim-rhs op (map f args)))]
      [(bind vs (if-rhs c (block tb tr) (block eb er)))
       (bind vs (if-rhs (f c) (block (subst-binds f tb) (map f tr)) (block (subst-binds f eb) (map f er))))])))

;; ---- Statements ------------------------------------------------------------------
(define (cond-var c)
  (unless (symbol? c) (fail "literal-condition ~s" c))
  (var c))

(define (rhs->erl rhs depth)
  (match rhs
    [(prim-rhs 'select (list c a b))
     (format "case ~a of true -> ~a; false -> ~a end" (cond-var c) (atom->erl a) (atom->erl b))]
    [(prim-rhs op (list a b)) (format "(~a ~a ~a)" (atom->erl a) (binop op) (atom->erl b))]
    [(prim-rhs op _) (fail "unknown-op ~s" op)]
    [(if-rhs c (block tb tr) (block eb er))
     (string-append "case " (cond-var c) " of\n"
                    (ind (+ depth 4)) "true ->\n" (body->erl tb (group tr) (+ depth 8)) ";\n"
                    (ind (+ depth 4)) "false ->\n" (body->erl eb (group er) (+ depth 8)) "\n"
                    (ind depth) "end")]))

(define (body->erl binds result depth)
  (string-join
   (append (for/list ([bd binds])
             (format "~a~a = ~a" (ind depth) (group (map param-name (bind-vars bd)))
                     (rhs->erl (bind-rhs bd) depth)))
           (list (string-append (ind depth) result)))
   ",\n"))

;; ---- Dispatch normal form --------------------------------------------------------
;; -> (values selector arms reject-outputs); arms: list of (list k binds outputs).
(define (dispatch-chain body scalar-tops)
  (let loop ([b body] [outs (block-results body)] [sel #f] [arms '()])
    (match b
      [(block '() _) (values sel (reverse arms) outs)]
      [(block (list (bind (list (param c 'bool)) (prim-rhs 'eq args))
                    (bind xs (if-rhs c-if then else)))
              _)
       (unless (eq? c-if c) (fail "dispatch-normal-form: condition ~s is not ~a" c-if c))
       (define-values (p k)
         (match args
           [(list (? symbol? p) (i64 k)) (values p k)]
           [(list (i64 k) (? symbol? p)) (values p k)]
           [_ (fail "dispatch-normal-form: ~a does not compare a parameter with a literal" c)]))
       (unless (memq p scalar-tops)
         (fail "dispatch-normal-form: ~a is not a top-level scalar parameter" p))
       (when (and sel (not (eq? sel p)))
         (fail "dispatch-normal-form: selector ~a differs from ~a" p sel))
       (when (assv k arms) (fail "dispatch-normal-form: duplicate literal ~a for ~a" k p))
       (define vars (map param-name xs))
       (define (through results)
         (for/list ([a outs])
           (cond [(and (symbol? a) (index-of vars a)) => (lambda (i) (list-ref results i))]
                 [else a])))
       (loop else (through (block-results else)) p
             (cons (list k (block-binds then) (through (block-results then))) arms))]
      [_ (fail "dispatch-normal-form: unexpected block shape ~s"
               (for/list ([bd (block-binds b)]) (map param-name (bind-vars bd))))])))

;; ---- Module ----------------------------------------------------------------------
;; p: a residual prog (the step program); module-name: the Erlang module name.
;; -> the module text. Fails closed on anything outside dispatch normal form.
(define (lower-erl p module-name)
  (residual-wf p)
  (unless (and (string? module-name) (regexp-match? #px"^[a-z][a-z0-9_]*$" module-name))
    (fail "invalid module name ~s" module-name))
  (match-define (prog fname params shape-in shape-out body) p)
  (when (memq fname erlang-reserved) (fail "function name ~a is an Erlang reserved word" fname))
  (when (eq? fname 'abi) (fail "function name abi is taken by abi/0"))
  (define param-names (map param-name params))
  (define tops (if (tuple? shape-in) (tuple-items shape-in) (list shape-in)))
  (define scalar-tops (filter symbol? tops))
  (define labels (shape-leaves shape-out))
  (define-values (sel arms reject) (dispatch-chain body scalar-tops))

  (define (check-scope kept used where)
    (define bound (bound-names kept))
    (for ([x (in-list (sort (hash-keys used) symbol<?))])
      (unless (or (memq x bound) (memq x param-names))
        (fail "dispatch-normal-form: ~a reads ~a outside its clause" where x))))
  (define (outputs->erl outs leaf)
    (define table (map cons labels outs))
    (let walk ([s shape-out])
      (match s
        [(tuple items) (format "{~a}" (string-join (map walk items) ","))]
        [l (leaf (cdr (assq l table)))])))
  (define (pattern s used lit)
    (match s
      [(tuple items)
       (define ps (for/list ([x items]) (pattern x used lit)))
       (if (andmap (lambda (q) (equal? q "_")) ps) "_" (format "{~a}" (string-join ps ",")))]
      [x (cond [(and lit (eq? x sel)) (number->string lit)]
               [(hash-ref used x #f) (var x)]
               [else "_"])]))
  (define (clause head body-text) (format "~a(~a) ->\n~a" fname (string-join head ",") body-text))

  (define arm-clauses
    (for/list ([arm arms])
      (match-define (list k binds outs) arm)
      (define (s a) (if (eq? a sel) (i64 k) a))
      (define outs* (map s outs))
      (define-values (kept used) (live (subst-binds s binds) outs*))
      (check-scope kept used (format "clause ~a" k))
      (clause (for/list ([e tops]) (pattern e used k))
              (body->erl kept (outputs->erl outs* atom->erl) 4))))

  (define catch-all
    (let ()
      (define-values (_kept used) (live '() reject))
      (check-scope '() used "the catch-all")
      (define table (map cons labels reject))
      (define in-tuples
        (for/list ([e tops] [i (in-naturals)] #:when (tuple? e)) (cons (shape-leaves e) i)))
      (define whole (make-hasheqv))
      (define leaf-used (make-hasheq))
      (define (leaf a) (when (symbol? a) (hash-set! leaf-used a #t)) (atom->erl a))
      (define (top-out s)
        (cond [(and (tuple? s)
                    (assoc (for/list ([l (shape-leaves s)]) (cdr (assq l table))) in-tuples))
               => (lambda (hit) (hash-set! whole (cdr hit) #t) (whole-var (cdr hit)))]
              [else (outputs->erl-sub s table leaf)]))
      (define result
        (if (tuple? shape-out)
            (format "{~a}" (string-join (map top-out (tuple-items shape-out)) ","))
            (top-out shape-out)))
      (define (needs-leaves? e) (ormap (lambda (x) (hash-ref leaf-used x #f)) (shape-leaves e)))
      (define head
        (for/list ([e tops] [i (in-naturals)])
          (cond [(symbol? e) (if (hash-ref leaf-used e #f) (var e) "_")]
                [(or (hash-ref whole i #f) (needs-leaves? e)) (whole-var i)]
                [else "_"])))
      (define unpack
        (for/list ([e tops] [i (in-naturals)] #:when (and (tuple? e) (needs-leaves? e)))
          (format "~a~a = ~a" (ind 4) (pattern e leaf-used #f) (whole-var i))))
      (clause head (string-join (append unpack (list (string-append (ind 4) result))) ",\n"))))

  (string-append
   (format "-module(~a).\n-export([~a/~a, abi/0]).\n\n" module-name fname (length tops))
   (string-join (append arm-clauses (list catch-all)) ";\n")
   ".\n\n"
   (abi-function shape-in shape-out)))

;; abi/0 (G1-14): the module also exports abi() -> #{in_words, out_words, in, out},
;; the frame layout read off the residual's shapes, so Erlang consumers (the
;; native check script) need not hard-code the cell count. `in` / `out` list one
;; entry per top-level parameter / result: a flat tuple of k words is k, a scalar
;; is the atom scalar, a nested tuple is the list of its entries' descriptions.
;; Purely numeric: no name reaches it. (Kept below the operator table so the
;; g1-mutants M8 patch applies at its recorded line numbers.)
(define (shape-desc s)
  (match s
    [(tuple items)
     (if (andmap symbol? items)
         (number->string (length items))
         (format "[~a]" (string-join (map shape-desc items) ",")))]
    [(? symbol?) "scalar"]))
(define (abi-function shape-in shape-out)
  (define (entries s) (if (tuple? s) (tuple-items s) (list s)))
  (format "abi() ->\n    #{in_words => ~a, out_words => ~a,\n      in => [~a],\n      out => [~a]}.\n"
          (length (shape-leaves shape-in)) (length (shape-leaves shape-out))
          (string-join (map shape-desc (entries shape-in)) ",")
          (string-join (map shape-desc (entries shape-out)) ",")))

(define (outputs->erl-sub s table leaf)
  (match s
    [(tuple items) (format "{~a}" (string-join (for/list ([x items]) (outputs->erl-sub x table leaf)) ","))]
    [l (leaf (cdr (assq l table)))]))

;; ---- Tests (neutral names; the shipped specs are lowered by
;; test-fixtures/erl-lower-test.rkt; erlc and the replay run in the native check)
(module+ test
  (require rackunit)
  (define (ty x t) (param x t))
  (define (eqb c p k) (bind (list (ty c 'bool)) (prim-rhs 'eq (list p (i64 k)))))
  ;; Shape: ((x0 x1) op q r) -> ((o0 o1) o2). Two arms on `op`, then reject.
  ;;  op=0: x0' = q <= x0 ? x0 - q : x0, tag 0 or -1; reads x0 and q, not x1 or r.
  ;;  op=1: x1' = 1 (when r > 0), tag 1; reads only r (x0 and x1 pass through).
  (define params (map (lambda (x) (ty x 'i64)) '(x0 x1 op q r)))
  (define shape-in (tuple (list (tuple '(x0 x1)) 'op 'q 'r)))
  (define shape-out (tuple (list (tuple '(o0 o1)) 'o2)))
  (define arm0
    (block (list (bind (list (ty 'g 'bool)) (prim-rhs 'le '(q x0)))
                 (bind (list (ty 'n0 'i64) (ty 't0 'i64))
                       (if-rhs 'g
                               (block (list (bind (list (ty 'd 'i64)) (prim-rhs 'sub '(x0 q)))) (list 'd (i64 0)))
                               (block '() (list 'x0 (i64 -1))))))
           '(n0 x1 t0)))
  (define arm1
    (block (list (bind (list (ty 'h 'bool)) (prim-rhs 'gt (list 'r (i64 0))))
                 (bind (list (ty 'm 'i64)) (prim-rhs 'select (list 'h (i64 1) 'x1)))
                 (bind (list (ty 't1 'i64)) (prim-rhs 'select (list 'h (i64 1) (i64 -1)))))
           '(x0 m t1)))
  (define (chain arm0 arm1 [tail (block '() (list 'x0 'x1 (i64 -1)))])
    (prog 'step params shape-in shape-out
          (block (list (eqb 'c0 'op 0)
                       (bind (list (ty 'a0 'i64) (ty 'a1 'i64) (ty 'a2 'i64))
                             (if-rhs 'c0 arm0
                                     (block (list (eqb 'c1 'op 1)
                                                  (bind (list (ty 'b0 'i64) (ty 'b1 'i64) (ty 'b2 'i64))
                                                        (if-rhs 'c1 arm1 tail)))
                                            '(b0 b1 b2)))))
                 '(a0 a1 a2))))
  (define p (chain arm0 arm1))

  ;; Pinned text: per-clause `_` for unread leaves (x1 and r in clause 0; the
  ;; selector position holds the literal), a whole-tuple catch-all.
  (check-equal?
   (lower-erl p "neutral_mod")
   (string-append
    "-module(neutral_mod).\n-export([step/4, abi/0]).\n\n"
    "step({X0,X1},0,Q,_) ->\n"
    "    G = (Q =< X0),\n"
    "    {N0,T0} = case G of\n"
    "        true ->\n"
    "            D = (X0 - Q),\n"
    "            {D,0};\n"
    "        false ->\n"
    "            {X0,-1}\n"
    "    end,\n"
    "    {{N0,X1},T0};\n"
    "step({X0,X1},1,_,R) ->\n"
    "    H = (R > 0),\n"
    "    M = case H of true -> 1; false -> X1 end,\n"
    "    T1 = case H of true -> 1; false -> -1 end,\n"
    "    {{X0,M},T1};\n"
    "step(Arg0,_,_,_) ->\n"
    "    {Arg0,-1}.\n\n"
    "abi() ->\n"
    "    #{in_words => 5, out_words => 3,\n"
    "      in => [2,scalar,scalar,scalar],\n"
    "      out => [2,scalar]}.\n"))

  ;; CRITIC-PATCH 5 positive control: a clause that leaves a parameter unread
  ;; lowers it to `_` (scalar and tuple leaf), and a clause reading nothing of a
  ;; tuple gets a single `_`.
  (define (heads text) (filter (lambda (l) (regexp-match? #rx"^step\\(" l)) (string-split text "\n")))
  (define narrow
    (chain (block '() (list (i64 5) (i64 6) 'q))
           (block (list (bind (list (ty 'e 'i64)) (prim-rhs 'add '(x1 r)))) (list 'x0 'e (i64 1)))))
  (check-equal? (heads (lower-erl narrow "neutral_mod"))
                '("step(_,0,Q,_) ->" "step({X0,X1},1,_,R) ->" "step(Arg0,_,_,_) ->"))
  ;; A clause-local bind that the clause does not read is dropped, and so is an
  ;; unread output of a multi-output `if` (no unused variable reaches erlc).
  (define dead
    (chain (block (list (bind (list (ty 'z 'i64)) (prim-rhs 'add '(x1 r)))
                        (bind (list (ty 'g 'bool)) (prim-rhs 'le '(q x0)))
                        (bind (list (ty 'n0 'i64) (ty 'u 'i64))
                              (if-rhs 'g (block '() (list 'q 'r)) (block '() (list 'x0 'x1)))))
                  (list 'n0 'x1 (i64 0)))
           arm1))
  (define dead-text (lower-erl dead "neutral_mod"))
  (check-not-false
   (string-contains? dead-text
                     (string-append "step({X0,X1},0,Q,_) ->\n    G = (Q =< X0),\n"
                                    "    N0 = case G of\n        true ->\n            Q;\n"
                                    "        false ->\n            X0\n    end,\n    {{N0,X1},0};\n"))
   dead-text)
  (define abi-text
    "abi() ->\n    #{in_words => 5, out_words => 3,\n      in => [2,scalar,scalar,scalar],\n      out => [2,scalar]}.\n")
  ;; abi/0 describes nested tuples recursively and scalar-only shapes too.
  (check-equal? (abi-function (tuple (list (tuple (list (tuple '(a b)) 'c)) 'd)) 'z)
                "abi() ->\n    #{in_words => 4, out_words => 1,\n      in => [[2,scalar],scalar],\n      out => [scalar]}.\n")
  ;; Zero clauses: only the catch-all.
  (check-equal? (lower-erl (prog 'step params shape-in shape-out (block '() (list 'x0 'x1 (i64 -1)))) "m")
                (string-append "-module(m).\n-export([step/4, abi/0]).\n\nstep(Arg0,_,_,_) ->\n    {Arg0,-1}.\n\n" abi-text))
  ;; A catch-all that permutes a tuple unpacks it instead of returning it whole.
  (check-equal? (lower-erl (prog 'step params shape-in shape-out (block '() (list 'x1 'x0 'q))) "m")
                (string-append "-module(m).\n-export([step/4, abi/0]).\n\nstep(Arg0,_,Q,_) ->\n    {X0,X1} = Arg0,\n    {{X1,X0},Q}.\n\n" abi-text))
  ;; Literal-first comparison is the same normal form; output is deterministic.
  (define flipped
    (prog 'step params shape-in shape-out
          (block (list (bind (list (ty 'c0 'bool)) (prim-rhs 'eq (list (i64 0) 'op)))
                       (bind (list (ty 'a0 'i64) (ty 'a1 'i64) (ty 'a2 'i64))
                             (if-rhs 'c0 arm0 (block '() (list 'x0 'x1 (i64 -1))))))
                 '(a0 a1 a2))))
  (check-equal? (heads (lower-erl flipped "m")) '("step({X0,X1},0,Q,_) ->" "step(Arg0,_,_,_) ->"))
  (check-equal? (lower-erl p "neutral_mod") (lower-erl p "neutral_mod"))

  ;; ---- Fail closed outside dispatch normal form ----
  (define (rejects rx q [m "neutral_mod"]) (check-exn rx (lambda () (lower-erl q m))))
  ;; an extra bind in the root block
  (rejects #rx"dispatch-normal-form: unexpected block shape"
           (prog 'step params shape-in shape-out
                 (block (list (bind (list (ty 'pre 'i64)) (prim-rhs 'add '(q r)))
                              (eqb 'c0 'op 0)
                              (bind (list (ty 'a0 'i64) (ty 'a1 'i64) (ty 'a2 'i64))
                                    (if-rhs 'c0 arm0 (block '() (list 'x0 'x1 'pre)))))
                        '(a0 a1 a2))))
  ;; a dispatch condition that is not an equality with a literal
  (rejects #rx"dispatch-normal-form: unexpected block shape"
           (prog 'step params shape-in shape-out
                 (block (list (bind (list (ty 'c0 'bool)) (prim-rhs 'gt (list 'op (i64 0))))
                              (bind (list (ty 'a0 'i64) (ty 'a1 'i64) (ty 'a2 'i64))
                                    (if-rhs 'c0 arm0 (block '() (list 'x0 'x1 (i64 -1))))))
                        '(a0 a1 a2))))
  (rejects #rx"does not compare a parameter with a literal"
           (prog 'step params shape-in shape-out
                 (block (list (bind (list (ty 'c0 'bool)) (prim-rhs 'eq '(op q)))
                              (bind (list (ty 'a0 'i64) (ty 'a1 'i64) (ty 'a2 'i64))
                                    (if-rhs 'c0 arm0 (block '() (list 'x0 'x1 (i64 -1))))))
                        '(a0 a1 a2))))
  ;; the selector inside a tuple, a different selector per level, a repeated literal
  (rejects #rx"x0 is not a top-level scalar parameter"
           (prog 'step params shape-in shape-out
                 (block (list (eqb 'c0 'x0 0)
                              (bind (list (ty 'a0 'i64) (ty 'a1 'i64) (ty 'a2 'i64))
                                    (if-rhs 'c0 arm0 (block '() (list 'x0 'x1 (i64 -1))))))
                        '(a0 a1 a2))))
  (define (two-level sel1 k1)
    (prog 'step params shape-in shape-out
          (block (list (eqb 'c0 'op 0)
                       (bind (list (ty 'a0 'i64) (ty 'a1 'i64) (ty 'a2 'i64))
                             (if-rhs 'c0 arm0
                                     (block (list (eqb 'c1 sel1 k1)
                                                  (bind (list (ty 'b0 'i64) (ty 'b1 'i64) (ty 'b2 'i64))
                                                        (if-rhs 'c1 arm1 (block '() (list 'x0 'x1 (i64 -1))))))
                                            '(b0 b1 b2)))))
                 '(a0 a1 a2))))
  (check-not-exn (lambda () (lower-erl (two-level 'op 1) "m")))
  (rejects #rx"selector q differs from op" (two-level 'q 1))
  (rejects #rx"duplicate literal 0 for op" (two-level 'op 0))
  ;; a clause reading a variable of the dispatch chain (here the level's condition)
  (rejects #rx"clause 0 reads c0 outside its clause"
           (chain (block (list (bind (list (ty 'w 'i64)) (prim-rhs 'select '(c0 q r)))) (list 'w 'x1 (i64 0)))
                  arm1))
  ;; reject outputs that read a chain variable
  (rejects #rx"clause 1 reads c1 outside its clause"
           (prog 'step params shape-in (tuple (list (tuple '(o0 o1)) 'o2 'o3))
                 (block (list (eqb 'c0 'op 0)
                              (bind (list (ty 'a0 'i64) (ty 'a1 'i64) (ty 'a2 'i64) (ty 'a3 'bool))
                                    (if-rhs 'c0 (block '() (list 'x0 'x1 (i64 0) (bool #t)))
                                            (block (list (eqb 'c1 'op 1)
                                                         (bind (list (ty 'b0 'i64) (ty 'b1 'i64) (ty 'b2 'i64))
                                                               (if-rhs 'c1 (block '() (list 'x0 'x1 (i64 1)))
                                                                       (block '() (list 'x0 'x1 (i64 -1))))))
                                                   '(b0 b1 b2 c1)))))
                        '(a0 a1 a2 a3))))
  ;; literal conditions inside a clause
  (rejects #rx"literal-condition"
           (chain (block (list (bind (list (ty 'w 'i64)) (prim-rhs 'select (list (bool #t) 'q 'r)))) (list 'w 'x1 (i64 0)))
                  arm1))
  (rejects #rx"literal-condition"
           (chain (block (list (bind (list (ty 'w 'i64))
                                     (if-rhs (bool #f) (block '() '(q)) (block '() '(r)))))
                         (list 'w 'x1 (i64 0)))
                  arm1))
  ;; not well-formed, bad module name, reserved function name
  (rejects #rx"residual-wf" (chain (block '() (list 'nope 'x1 (i64 0))) arm1))
  (rejects #rx"invalid module name" p "Bad-Name")
  (rejects #rx"reserved word" (struct-copy prog p [name 'receive]))
  (rejects #rx"taken by abi/0" (struct-copy prog p [name 'abi])))
