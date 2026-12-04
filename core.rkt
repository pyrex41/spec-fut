#lang rosette
(require racket/match "sequent.rkt")
(provide eval-core render-core)

;; Expressions contain literals, variable names and binary core applications.
;; Supplying a path condition enables the signed arithmetic proof at each node.
(define (eval-core expr env [path #f] #:check? [check? #f])
  (define (child e sort [context path])
    (term-value (expect (eval-core e env context #:check? check?) sort)))
  (match expr
    [#t (term 'bool #t)]
    [(? exact-integer? n)
     (unless (<= 0 n hi) (error 'core "invalid literal ~a" n))
     (term 'int n)]
    [(? string? x) (term 'int (hash-ref env x))]
    [(list "and" a b)
     (define left (child a 'bool))
     (define right (child b 'bool (&& path left)))
     (term 'bool (&& left right))]
    [(list op a b)
     (define left (child a 'int))
     (define right (child b 'int))
     (match op
       [(or "+" "-")
        (define value ((if (equal? op "+") + -) left right))
        (when check? (discharge path (<= lo value hi) expr))
        (term 'int value)]
       ["=" (term 'bool (= left right))]
       [">" (term 'bool (> left right))]
       ["<=" (term 'bool (<= left right))])]))

(define (render-core expr target)
  (match expr
    [#t (if (eq? target 'c) "1" "'true")]
    [(? exact-integer? n) (~a n)]
    [(? string? x) x]
    [(list op a b)
     (define lhs (render-core a target))
     (define rhs (render-core b target))
     (case target
       [(c) (format "(~a ~a ~a)" lhs (match op ["and" "&&"] ["=" "=="] [_ op]) rhs)]
       [(lfe) (format "(~a ~a ~a)" (match op ["and" "andalso"] ["=" "=:="] ["<=" "=<"] [_ op]) lhs rhs)])]))
