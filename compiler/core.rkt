#lang rosette
;; What is left of the old K-IR kernel after the cutover (G1-12). eval-core and
;; render-core are deleted: the K-IR meaning is kir-interp.rkt (k-eval/k-step,
;; run under the domains of kir-dom.rkt), and the emitted C/Erlang are lowerings
;; of the translation-validated residual (lower-c.rkt, lower-erl.rkt, abi.rkt).
;; The old eval-core unit cases (checked get/set/sum, symbolic out-of-range index,
;; out-of-range cell value) are covered under neutral names by kir-dom.rkt's test
;; submodule.
;;
;; concrete-tree? is the guard kir-verify applies to every elaborated AST before
;; it is evaluated or specialized: rules must return concrete trees of strings,
;; exact integers, booleans and lists, never Rosette terms.
(provide concrete-tree?)

(define (concrete-tree? x)
  (and (concrete? x)
       (cond [(pair? x) (and (concrete-tree? (car x)) (concrete-tree? (cdr x)))]
             [else (or (null? x) (string? x) (exact-integer? x) (boolean? x))])))

(module+ test
  (require rackunit)
  (define-symbolic n integer?)
  (define-symbolic b boolean?)
  (check-true (concrete-tree? '("and" ("<=" 0 "to") ("set" "xs" 0 ("+" ("get" "xs" 0) 1)))))
  (check-true (concrete-tree? #t))
  (check-true (concrete-tree? '()))
  (check-false (concrete-tree? n))
  (check-false (concrete-tree? (list "+" n 1)))
  (check-false (concrete-tree? (list "and" b #t)))
  (check-false (concrete-tree? (list "+" (if b 1 2) 1)))
  (check-false (concrete-tree? 1.5))
  (check-false (concrete-tree? 'sym))
  (check-false (concrete-tree? (vector 1 2))))
