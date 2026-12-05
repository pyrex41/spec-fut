#lang rosette
(require "sequent.rkt" "core.rkt" racket/match)
(provide ledger-rules domain vars rule-vars)
(define-symbolic balance frozen amount integer?)
(define vars (hash "balance" balance "amount" amount "frozen" frozen))
(define rule-vars (make-parameter vars))
(define domain (&& (<= 0 balance hi) (<= 0 frozen 1) (<= lo amount hi)))

(define-rule (truth G derive) #t () => (term 'bool #t))
(define-rule (integer G derive) (? exact-integer? n) () => (term 'int n))
(define-rule (variable G derive) (? string? x) () => (term 'int x))

(define-rule (conjunction G derive) (list "and" a b rest ...)
  ([left <- G a 'bool]
   [right <- (&& G (term-value (expect (eval-core (term-value left) (rule-vars)) 'bool)))
          (if (null? rest) b (list* "and" b rest)) 'bool])
  => (term 'bool (list "and" (term-value left) (term-value right))))

(define-rule (arithmetic G derive) (list (and op (or "+" "-")) a b)
  ([left <- G a 'int] [right <- G b 'int])
  => (term 'int (list op (term-value left) (term-value right))))

(define-rule (comparison G derive) (list (and op (or "=" "!=" ">" "<=")) a b)
  ([left <- G a 'int] [right <- G b 'int])
  => (term 'bool (list op (term-value left) (term-value right))))

(define ledger-rules (list truth integer variable conjunction arithmetic comparison))
