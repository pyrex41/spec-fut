#lang rosette
(require racket/match "../compiler/sequent.rkt")
(provide rules)

;; Business-level predicates elaborate to expressions checked by the core rules.
(define-rule (positive-amount G recur) (list "positive-amount" x)
  ([result <- G (list ">" x 0) 'bool]) => result)

(define rules (list positive-amount))
