#lang rosette
(require racket/match "core.rkt" "sequent.rkt" "vc-scope.rkt")
(provide drive-array validate-array)

;; Finite, first-order driving. Each reduction removes a write from the
;; array being read. Unknown aliasing leaves a residual read of the update.
(define (drive-array source env path)
  (define (index e) (term-value (expect (eval-core e env) 'int)))
  (define (implies? p)
    (unsat? (fresh-vc (verify (assert (=> path p))))))
  (define (read-cell array i)
    (match array
      [(list "set" prior j value)
       (define same (= (index i) (index j)))
       (cond [(implies? same) value]
             [(implies? (! same)) (read-cell prior i)]
             [else (list "get" array i)])]
      [_ (list "get" array i)]))
  (define (drive e)
    (match e
      [(list "get" a i) (read-cell (drive a) (drive i))]
      [(list op args ...) (cons op (map drive args))]
      [_ e]))
  (drive source))

;; The candidate is untrusted. Reinterpret both expressions independently.
(define (validate-array source candidate env path)
  (define (cells e)
    (unless (concrete-tree? e) (error 'specialize "symbolic array syntax"))
    (bounded-array-cells
     (term-value (expect (fresh-vc (eval-core e env path #:check? #t)) 'array))))
  (define before (cells source))
  (define after (cells candidate))
  (discharge path (apply && (map = before after)) candidate "residual-equivalence")
  candidate)

(module+ test
  (require rackunit)
  (define-symbolic i j integer?)
  (define env (hash "balances" (bounded-array '(10 20) hi) "from" i "to" j))
  (define domain (&& (<= 0 i 1) (<= 0 j 1)))
  (define src '("set" "balances" "to" ("get" ("set" "balances" "from" 7) "to")))
  (define distinct '("set" "balances" "to" ("get" "balances" "to")))
  (define (run path) (validate-array src (drive-array src env path) env path))
  (check-equal? (run domain) src)
  (check-equal? (run (&& domain (= i j))) '("set" "balances" "to" 7))
  (check-equal? (run (&& domain (! (= i j)))) distinct)
  (check-exn #rx"cannot derive safety" (lambda () (validate-array src distinct env domain)))
  (check-exn #rx"cannot derive safety"
             (lambda () (validate-array src '("set" "balances" 2 0) env domain))))
