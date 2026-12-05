#lang rosette
(require racket/match "sequent.rkt")
(provide eval-core render-core concrete-tree? (struct-out bounded-array))

(define (concrete-tree? x)
  (and (concrete? x)
       (cond [(pair? x) (and (concrete-tree? (car x)) (concrete-tree? (cdr x)))]
             [else (or (null? x) (string? x) (exact-integer? x) (boolean? x))])))
(struct bounded-array (cells limit) #:transparent)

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
    [(? string? x)
     (define value (hash-ref env x))
     (term (if (bounded-array? value) 'array 'int) value)]
    [(list "get" arr idx)
     (define cells (bounded-array-cells (child arr 'array)))
     (define index (child idx 'int))
     (when check? (discharge path (<= 0 index (sub1 (length cells))) expr "array-index"))
     (term 'int (for/fold ([value 0]) ([cell cells] [i (in-naturals)])
                  (if (= index i) cell value)))]
    [(list "set" arr idx val)
     (define array (child arr 'array))
     (define cells (bounded-array-cells array))
     (define index (child idx 'int))
     (define value (child val 'int))
     (when check?
       (discharge path (<= 0 index (sub1 (length cells))) expr "array-index")
       (discharge path (<= 0 value (bounded-array-limit array)) expr "array-value"))
     (term 'array (bounded-array
                   (for/list ([cell cells] [i (in-naturals)]) (if (= index i) value cell))
                   (bounded-array-limit array)))]
    [(list "sum" arr)
     (define value (apply + (bounded-array-cells (child arr 'array))))
     (when check? (discharge path (<= lo value hi) expr))
     (term 'int value)]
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
       ["!=" (term 'bool (! (= left right)))]
       [">" (term 'bool (> left right))]
       ["<=" (term 'bool (<= left right))])]))

(define (render-core expr target [capacity 4])
  (define (r e) (render-core e target capacity))
  (match expr
    [#t (if (eq? target 'c) "1" "true")]
    [(? exact-integer? n) (~a n)]
    [(? string? x) (if (eq? target 'erl) (string-titlecase x) x)]
    [(list "get" a i)
     (case target [(c) (format "(~a).cells[~a]" (r a) (r i))]
                  [(erl) (format "element((~a) + 1, ~a)" (r i) (r a))])]
    [(list "set" a i v)
     (case target [(c) (format "set_cell(~a, ~a, ~a)" (r a) (r i) (r v))]
                  [(erl) (format "setelement((~a) + 1, ~a, ~a)" (r i) (r a) (r v))])]
    [(list "sum" a)
     (r (foldl (lambda (i acc) (list "+" acc (list "get" a i))) 0 (range capacity)))]
    [(list op a b)
     (define lhs (r a))
     (define rhs (r b))
     (case target
       [(c) (format "(~a ~a ~a)" lhs (match op ["and" "&&"] ["=" "=="] ["!=" "!="] [_ op]) rhs)]
       [(erl) (format "(~a ~a ~a)" lhs (match op ["and" "andalso"] ["=" "=:="] ["!=" "=/="] ["<=" "=<"] [_ op]) rhs)])]))

(module+ test
  (require rackunit)
  (define-symbolic index integer?)
  (define env (hash "balances" (bounded-array '(1 2 3 4) hi)
                    "frozen" (bounded-array '(0 0 1 0) 1)
                    "index" index))
  (define path (<= 0 index 3))
  (check-equal? (term-value (eval-core '("get" "balances" 2) env #t #:check? #t)) 3)
  (check-equal? (term-value (eval-core '("sum" ("set" "balances" 0 5)) env #t #:check? #t)) 14)
  (check-not-exn (lambda () (eval-core '("get" "balances" "index") env path #:check? #t)))
  (check-exn exn:fail? (lambda () (eval-core '("get" "balances" "index") env #t #:check? #t)))
  (check-exn exn:fail? (lambda () (eval-core '("set" "frozen" 0 2) env #t #:check? #t))))
