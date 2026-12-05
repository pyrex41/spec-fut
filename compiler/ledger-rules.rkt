#lang rosette
(require "sequent.rkt" "core.rkt" racket/match)
(provide ledger-rules rule-vars)

(define rule-vars (make-parameter (hash)))

(define-rule (truth G derive) #t () => (term 'bool #t))
(define-rule (integer G derive) (? exact-integer? n) () => (term 'int n))
(define-rule (array-var G derive) (and x (or "balances" "frozen")) () => (term 'array x))
(define-rule (variable G derive) (? string? x) () => (term 'int x))

(define-rule (array-get G derive) (list "get" a i)
  ([arr <- G a 'array] [idx <- G i 'int])
  => (term 'int (list "get" (term-value arr) (term-value idx))))

(define-rule (array-set G derive) (list "set" a i v)
  ([arr <- G a 'array] [idx <- G i 'int] [val <- G v 'int])
  => (term 'array (list "set" (term-value arr) (term-value idx) (term-value val))))

(define-rule (array-sum G derive) (list "sum" a)
  ([arr <- G a 'array])
  => (term 'int (list "sum" (term-value arr))))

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

(define ledger-rules
  (list truth integer array-var variable array-get array-set array-sum
        conjunction arithmetic comparison))
