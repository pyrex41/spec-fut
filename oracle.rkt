#lang racket
(require json "compiler.rkt" "core.rkt" "ledger-policy.rkt" (only-in "sequent.rkt" term-value))
;; Output Erlang terms consumed by the OTP qualification. Both generated targets
;; must agree with these concrete evaluations of the application expression tree.
(define judge (make-judgment (append rules ledger-rules)))
(define clauses
  (for/hash ([row (call-with-input-file "ledger-legacy.json" read-json)] [id (in-naturals)])
    (values id (checked-transition row id judge))))
(define (step b f event amount)
  (define env (hash "balance" b "frozen" f "amount" amount))
  (define (value e) (term-value (eval-core e env)))
  (match (hash-ref clauses event #f)
    [(list tag guard balance frozen) #:when (value guard)
     (list (value balance) (value frozen) tag)]
    [_ (list b f -1)]))
(random-seed 42)
(for/fold ([balance 10]) ([i (in-range 10000)])
  (define event (if (zero? i) 0 (random 2)))
  (define amount (if (zero? i) 7 (- (random 200) 50)))
  (match-define (list b f tag) (step balance 0 event amount))
  (printf "{~a,~a,~a,{~a,~a,~a}}.~n" balance event amount b f tag)
  (if (= i 9999) (void) b))
