#lang rosette
(require "vc-scope.rkt" racket/match (for-syntax syntax/parse))
(provide (all-defined-out))

(struct term (sort value) #:transparent)
(define hi (sub1 (expt 2 63)))
(define lo (- (expt 2 63)))

(define (discharge gamma proposition source)
  (define result (fresh-vc (verify (assert (=> gamma proposition)))))
  (unless (unsat? result)
    (error 'range "cannot derive safety for ~s: ~a" source result)))

(define (expect t sort)
  (unless (eq? (term-sort t) sort)
    (error 'typing "expected ~a, got ~a" sort (term-sort t)))
  t)

;; A rule matches a conclusion and discharges its ordered premises.
;; Gamma and the recursive judgment are lexical bindings supplied by the author.
(define-syntax (define-rule stx)
  (syntax-parse stx
    [(_ (name:id gamma:id recur:id) pattern
        ([binding:id (~datum <-) context:expr input:expr sort:expr] ...)
        ((~datum verify) obligation:expr) ...
        (~datum =>) conclusion:expr)
     #'(define (name gamma recur source)
         (match source
           [pattern
            (let* ([binding (expect (recur context input) sort)] ...)
              (discharge gamma obligation (list 'name source)) ...
              conclusion)]
           [_ #f]))]))

(define (make-judgment rules)
  (define (derive gamma source fuel)
    (when (<= fuel 0) (error 'derive "proof depth exhausted at ~s" source))
    (define (recur context e) (derive context e (sub1 fuel)))
    (or (for/or ([rule rules]) (rule gamma recur source))
        (error 'derive "no rule for ~s" source)))
  derive)
