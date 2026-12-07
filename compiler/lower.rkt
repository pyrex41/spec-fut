#lang racket/base
;; Shared lowering walker (G1-DESIGN §8). Trusted, app-neutral: it knows the
;; residual grammar (residual.rkt) and nothing else.
;;
;; lower-block walks a residual Block in destination-passing style. The emitter
;; supplies three callbacks, each returning a list of output lines:
;;   (prim var type op atoms)          one `(bind ((var : type)) (prim op atoms...))`
;;   (if vars types c then-lines else-lines)
;;                                     one `(bind ((var : type) ...) (if c B1 B2))`;
;;                                     B1 and B2 were already lowered with the
;;                                     bind's vars as their destinations
;;   (move dest atom)                  store a block result into its destination
;; Destinations are opaque to the walker (the emitter's own lvalues: output words
;; at the root, join variables inside an `if`).
;;
;; prog-types maps every parameter and bound variable to its type; names-read is
;; the set of names a block reads (bind arguments, `if` conditions, results), so
;; an emitter can elide parameters that DCE left unused.
(require racket/list racket/match "residual.rkt")
(provide (struct-out lowering) lower-block prog-types names-read)

(struct lowering (prim if move))

(define (lower-block L b dests)
  (match b
    [(block binds results)
     (unless (= (length dests) (length results))
       (error 'lower "block has ~a results for ~a destinations" (length results) (length dests)))
     (append
      (append*
       (for/list ([bd binds])
         (match bd
           [(bind (list (param x t)) (prim-rhs op args)) ((lowering-prim L) x t op args)]
           [(bind (list (param xs ts) ...) (if-rhs c then else))
            ((lowering-if L) xs ts c (lower-block L then xs) (lower-block L else xs))]
           [_ (error 'lower "unknown bind ~s" bd)])))
      (append* (for/list ([d dests] [a results]) ((lowering-move L) d a))))]
    [_ (error 'lower "unknown block ~s" b)]))

;; p must already have passed residual-wf (names are globally unique).
(define (prog-types p)
  (define h (make-hasheq))
  (for ([pm (prog-params p)]) (hash-set! h (param-name pm) (param-type pm)))
  (let walk ([b (prog-body p)])
    (for ([bd (block-binds b)])
      (for ([v (bind-vars bd)]) (hash-set! h (param-name v) (param-type v)))
      (match (bind-rhs bd)
        [(if-rhs _ then else) (walk then) (walk else)]
        [_ (void)])))
  h)

(define (names-read b)
  (define h (make-hasheq))
  (define (use! a) (when (symbol? a) (hash-set! h a #t)))
  (let walk ([b b])
    (for ([bd (block-binds b)])
      (match (bind-rhs bd)
        [(prim-rhs _ args) (for-each use! args)]
        [(if-rhs c then else) (use! c) (walk then) (walk else)]))
    (for-each use! (block-results b)))
  h)

(module+ test
  (require rackunit)
  (define p
    (prog 'f (list (param 'x 'i64) (param 'y 'i64) (param 'z 'i64)) (tuple '(x y z)) (tuple '(o0 o1))
          (block (list (bind (list (param 'c 'bool)) (prim-rhs 'gt '(x y)))
                       (bind (list (param 'r 'i64) (param 's 'bool))
                             (if-rhs 'c
                                     (block (list (bind (list (param 'd 'i64)) (prim-rhs 'sub '(x y)))) (list 'd (bool #t)))
                                     (block '() (list (i64 0) 'c)))))
                 (list 'r (i64 7)))))
  (check-equal? (residual-wf p) p)
  ;; A tracing lowering: the walk order and the destinations each block gets.
  (define L
    (lowering (lambda (x t op args) (list (list 'prim x t op args)))
              (lambda (xs ts c th el) (list (list 'if xs ts c th el)))
              (lambda (d a) (list (list 'move d a)))))
  (check-equal? (lower-block L (prog-body p) '(out0 out1))
                (list '(prim c bool gt (x y))
                      (list 'if '(r s) '(i64 bool) 'c
                            (list '(prim d i64 sub (x y)) '(move r d) (list 'move 's (bool #t)))
                            (list (list 'move 'r (i64 0)) '(move s c)))
                      '(move out0 r) (list 'move 'out1 (i64 7))))
  (check-exn #rx"2 results for 1 destinations" (lambda () (lower-block L (prog-body p) '(out0))))
  (check-exn #rx"unknown bind" (lambda () (lower-block L (block (list '(bind x)) '()) '())))
  (define types (prog-types p))
  (check-equal? (for/list ([x '(x y z c r s d)]) (hash-ref types x)) '(i64 i64 i64 bool i64 bool i64))
  ;; z is a parameter nobody reads.
  (check-equal? (sort (hash-keys (names-read (prog-body p))) symbol<?) '(c d r x y)))
