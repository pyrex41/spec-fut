#lang rosette
;; K-IR primitive table (G1-DESIGN §3.2, §6). Trusted.
;;
;; One table, shared by every semantics of K-IR: the symbolic domain (D-sym), the
;; concrete domain (D-conc), the partial evaluator's constant folding (D-pe) and
;; the residual evaluator. Each entry fixes the primitive's arity, argument and
;; result sorts, its meaning (a function that works on concrete values and on
;; Rosette terms alike), and the precondition its result must satisfy together
;; with the diagnostic rule that names a violation.
;;
;; add/sub are mathematical integers (current-bitwidth #f in the compiler); their
;; precondition is the signed 64-bit range, which verification discharges and the
;; residual never checks at run time.
(require (only-in "sequent.rkt" lo hi))
(provide (struct-out prim-entry) prim-table prim-names prim-ref prim-apply
         prim-pre prim-rule prim-sort)

;; name: symbol. args: list of sorts ('int | 'bool | 'any). result: sort, or 'any
;; for select (the sort of its arms). fn: the semantics. pre: #f, or a function
;; of the result giving the proposition that must hold. rule: diagnostic rule
;; string for a failed pre, or #f.
(struct prim-entry (name args result fn pre rule) #:transparent)

(define (signed-range v) (<= lo v hi))

(define prim-table
  (list (prim-entry 'add '(int int) 'int (lambda (a b) (+ a b)) signed-range "signed-range")
        (prim-entry 'sub '(int int) 'int (lambda (a b) (- a b)) signed-range "signed-range")
        (prim-entry 'eq '(int int) 'bool (lambda (a b) (= a b)) #f #f)
        (prim-entry 'ne '(int int) 'bool (lambda (a b) (! (= a b))) #f #f)
        (prim-entry 'gt '(int int) 'bool (lambda (a b) (> a b)) #f #f)
        (prim-entry 'le '(int int) 'bool (lambda (a b) (<= a b)) #f #f)
        (prim-entry 'select '(bool any any) 'any (lambda (c a b) (if c a b)) #f #f)))

(define prim-names (map prim-entry-name prim-table))

(define (prim-ref name)
  (or (findf (lambda (e) (eq? (prim-entry-name e) name)) prim-table)
      (error 'prims "unknown primitive ~s" name)))

;; Applies a primitive to argument values (concrete or symbolic). Fails closed on
;; an unknown name or a wrong argument count.
(define (prim-apply name . args)
  (define e (prim-ref name))
  (unless (= (length args) (length (prim-entry-args e)))
    (error 'prims "~a expects ~a arguments, got ~a" name (length (prim-entry-args e)) (length args)))
  (apply (prim-entry-fn e) args))

(define (prim-pre name) (prim-entry-pre (prim-ref name)))
(define (prim-rule name) (prim-entry-rule (prim-ref name)))
(define (prim-sort name) (prim-entry-result (prim-ref name)))

(module+ test
  (require rackunit)
  (check-equal? prim-names '(add sub eq ne gt le select))
  (check-equal? (prim-apply 'add 2 3) 5)
  (check-equal? (prim-apply 'sub 2 3) -1)
  (check-equal? (prim-apply 'add hi 1) (+ hi 1)) ; mathematical, not wrapping
  (check-equal? (map (lambda (op) (prim-apply op 1 1)) '(eq ne gt le)) '(#t #f #f #t))
  (check-equal? (map (lambda (op) (prim-apply op 2 1)) '(eq ne gt le)) '(#f #t #t #f))
  (check-equal? (map (lambda (op) (prim-apply op 1 2)) '(eq ne gt le)) '(#f #t #f #t))
  (check-equal? (prim-apply 'select #t 1 2) 1)
  (check-equal? (prim-apply 'select #f 1 2) 2)
  (check-equal? (prim-apply 'select #f #t #f) #f)
  (check-true ((prim-pre 'add) hi))
  (check-false ((prim-pre 'add) (+ hi 1)))
  (check-false ((prim-pre 'sub) (- lo 1)))
  (check-equal? (prim-rule 'sub) "signed-range")
  (check-false (prim-pre 'le))
  (check-equal? (map prim-sort prim-names) '(int int bool bool bool bool any))
  (check-exn #rx"unknown primitive" (lambda () (prim-apply 'mul 1 2)))
  (check-exn #rx"expects 2 arguments" (lambda () (prim-apply 'add 1)))
  ;; The same functions build Rosette terms.
  (define-symbolic x y integer?)
  (check-true (unsat? (verify (assert (equal? (prim-apply 'le x y) (<= x y))))))
  (check-true (unsat? (verify (assert (equal? (prim-apply 'select (prim-apply 'eq x 0) y x)
                                              (if (= x 0) y x)))))))
