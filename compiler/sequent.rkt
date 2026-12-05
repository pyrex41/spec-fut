#lang rosette
(require "diagnostics.rkt" "vc-scope.rkt" racket/match (for-syntax syntax/parse))
(provide (all-defined-out))

(struct term (sort value) #:transparent)
(define hi (sub1 (expt 2 63)))
(define lo (- (expt 2 63)))

(define diagnostic-vars (make-parameter (hash)))
(define (discharge gamma proposition source [rule "signed-range"])
  (define result (fresh-vc (verify (assert (=> gamma proposition)))))
  (unless (unsat? result)
    (parameterize ([current-expr (~s source)] [current-rule rule])
      (define model (if (sat? result)
                        (for/hasheq ([(key var) (in-hash (diagnostic-vars))])
                          (values (string->symbol key)
                                  (evaluate var (complete-solution result (list var)))))
                        (hash)))
      (raise-diagnostic (format "cannot derive safety for ~s" source) model))))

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
              (discharge gamma obligation (list 'name source) (~a 'name)) ...
              conclusion)]
           [_ #f]))]))

(define (make-judgment rules)
  (define (derive gamma source fuel)
    (when (<= fuel 0) (error 'derive "proof depth exhausted at ~s" source))
    (define (recur context e) (derive context e (sub1 fuel)))
    (or (for/or ([rule rules]) (rule gamma recur source))
        (error 'derive "no rule for ~s" source)))
  derive)

(module+ test
  (require rackunit)
  (define-rule (custom-obligation G recur) (list "custom-obligation") ()
    (verify #f)
    => (term 'bool #t))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "custom-obligation")))
   (lambda () (custom-obligation #t void '("custom-obligation")))))
