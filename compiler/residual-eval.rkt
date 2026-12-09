#lang rosette
;; Residual IR semantics (G1-DESIGN §6). Trusted: translation validation
;; (kir-tv.rkt) compares eval-res of the residual against the K-IR interpreter.
;; Split out of residual.rkt at G2-03 so that the emitters' import closure holds
;; only the residual syntax: this module is outside that closure, so it may
;; require prims.rkt, and the residual ops apply prims.rkt's table (one
;; semantics, G2-DESIGN §8 F8). add/sub are mathematical integers there
;; (overflow freedom is TV2's job).
(require racket/match (only-in "sequent.rkt" lo hi) (only-in "prims.rkt" prim-apply) "residual.rkt")
(provide eval-res)

(define (arg-ok? t v)
  (if (term? v)
      (eq? (type-of v) (if (eq? t 'i64) integer? boolean?))
      (if (eq? t 'i64) (and (exact-integer? v) (<= lo v hi)) (boolean? v))))

;; (eval-res p args [on-prim]) -> flat list of root results; args are concrete or
;; symbolic. wf runs first and concretely: under a symbolic `if`, Rosette would
;; turn an error inside a branch into an assertion instead of an exception. wf
;; also rejects any op outside residual-ops, so prim-apply only sees residual ops.
;; Both arms of an `if` are evaluated and merged per result, under the path
;; condition pc of the enclosing `if`s, so the optional hook
;; (on-prim pc op value bind) sees every prim node exactly once (TV2, kir-tv.rkt).
;; Invariant: concrete inputs evaluate the dead arm too, so every prim must stay
;; total and pure (prim-apply checks no pre-condition); tested below.
(define (eval-res p args [on-prim void])
  (residual-wf p)
  (define params (prog-params p))
  (unless (= (length args) (length params)) (error 'eval-res "arity ~a/~a" (length args) (length params)))
  (for ([pm params] [v args])
    (unless (arg-ok? (param-type pm) v) (error 'eval-res "bad-arg ~a ~s" (param-name pm) v)))
  (define (atom a env) (match a [(i64 n) n] [(bool b) b] [(? symbol? x) (hash-ref env x)]))
  (define (walk b env pc)
    (define inner
      (for/fold ([e env]) ([bd (block-binds b)])
        (define vals
          (match (bind-rhs bd)
            [(prim-rhs op args)
             (define v (apply prim-apply op (for/list ([a args]) (atom a e))))
             (on-prim pc op v bd)
             (list v)]
            [(if-rhs c then else)
             (define cv (atom c e))
             (for/list ([x (walk then e (&& pc cv))] [y (walk else e (&& pc (! cv)))]) (if cv x y))]))
        (for/fold ([e e]) ([v (bind-vars bd)] [x vals]) (hash-set e (param-name v) x))))
    (for/list ([a (block-results b)]) (atom a inner)))
  (walk (prog-body p) (for/fold ([e (hasheq)]) ([pm params] [v args]) (hash-set e (param-name pm) v)) #t))

(module+ test
  (require rackunit (only-in "prims.rkt" prim-names prim-table prim-entry-name prim-entry-args
                             prim-entry-result)
           (submod "residual.rkt" test))
  (current-bitwidth #f)

  ;; residual.rkt keeps its own op table (it may not require prims.rkt); the two
  ;; name the same ops in the same order.
  (check-equal? residual-ops prim-names)

  ;; ... and residual-wf types every op with prims.rkt's signature (G2-03: the
  ;; op-sort half of F8 stays a local table in residual.rkt for emitter purity,
  ;; so it is pinned here). Prim sorts map int -> i64, bool -> bool; an `any`
  ;; arg/result is instantiated at both i64 and bool. For each instance a
  ;; one-bind program with params of the declared arg sorts is accepted with the
  ;; declared result sort, rejected (bind-sort) with the other result sort, and
  ;; rejected (ill-sorted) when any one arg sort is flipped or an arg is dropped.
  (define (flip t) (if (eq? t 'i64) 'bool 'i64))
  (define (one-bind op arg-sorts res-sort)
    (define xs (for/list ([i (in-range (length arg-sorts))]) (string->symbol (format "a~a" i))))
    (prog 'pin (for/list ([x xs] [t arg-sorts]) (param x t)) (tuple xs) 'o
          (block (list (bind (list (param 'r res-sort)) (prim-rhs op xs))) '(r))))
  (define instances
    (for*/list ([e prim-table]
                [s '(i64 bool)]
                #:when (or (eq? s 'i64)
                           (memq 'any (cons (prim-entry-result e) (prim-entry-args e)))))
      (define (inst t) (case t [(int) 'i64] [(bool) 'bool] [(any) s]))
      (list (prim-entry-name e) (map inst (prim-entry-args e)) (inst (prim-entry-result e)))))
  (check-equal? (length instances) (add1 (length prim-names)) "select has two instances")
  (for ([in instances])
    (define op (car in))
    (define args (cadr in))
    (define res (caddr in))
    (define p (one-bind op args res))
    (check-equal? (residual-wf p) p (format "~a ~s -> ~a" op args res))
    (check-exn #rx"bind-sort" (lambda () (residual-wf (one-bind op args (flip res)))))
    (for ([i (in-range (length args))])
      (define bad (for/list ([t args] [j (in-naturals)]) (if (= i j) (flip t) t)))
      (check-exn #rx"ill-sorted" (lambda () (residual-wf (one-bind op bad res)))
                 (format "~a ~s" op bad)))
    (check-exn #rx"ill-sorted" (lambda () (residual-wf (one-bind op (cdr args) res)))))

  ;; eval-res on concrete inputs.
  (check-equal? (eval-res step '(10 20 #f 0 3)) '(7 23 #f 0))
  (check-equal? (eval-res step '(10 20 #f 0 -3)) '(10 20 #f 0))
  (check-equal? (eval-res step '(10 20 #f 1 30)) '(10 20 #t -1))
  (check-equal? (eval-res step '(10 20 #f 2 3)) '(10 20 #f 1))
  (check-equal? (eval-res tiny '(-1)) '(#f))
  (check-exn #rx"bad-arg" (lambda () (eval-res tiny (list (add1 hi)))))
  (check-exn #rx"bad-arg" (lambda () (eval-res tiny '(#t))))
  (check-exn #rx"arity" (lambda () (eval-res tiny '())))

  ;; A concrete `if` evaluates its dead arm too (see the invariant above): here
  ;; the dead arm computes add(hi, 1), outside the signed range, and eval-res
  ;; still returns the live arm's result; the hook sees both arms' prims.
  (define dead-arm
    (prog 'dead (list (param 'x 'i64)) 'x 'o
          (block (list (bind (list (param 'c 'bool)) (prim-rhs 'eq (list 'x (i64 0))))
                       (bind (list (param 'r 'i64))
                             (if-rhs 'c
                                     (block (list (bind (list (param 'big 'i64))
                                                        (prim-rhs 'add (list (i64 hi) (i64 1)))))
                                            '(big))
                                     (block (list (bind (list (param 'y 'i64))
                                                        (prim-rhs 'sub (list 'x (i64 1)))))
                                            '(y)))))
                 '(r))))
  (check-equal? (eval-res dead-arm '(5)) '(4))
  (define seen '())
  (check-equal? (eval-res dead-arm '(5) (lambda (pc op v bd) (set! seen (cons op seen)))) '(4))
  (check-equal? (reverse seen) '(eq add sub))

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

  ;; eval-res fails closed on every program residual-wf rejects (residual.rkt's
  ;; `rejects` cases), with the same diagnostic.
  (check-true (> (length rejected) 20))
  (for ([r rejected])
    (check-exn (car r) (lambda () (eval-res (cdr r) '(1 #t))))))
