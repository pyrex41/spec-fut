#lang rosette
(require racket/match "sequent.rkt")
(provide protocol-rules check-protocol)

;; A transaction token is introduced by begin and consumed by commit or abort.
;; The context is the set of live tokens. The conclusion carries the exit context.
(define (effect tokens) (term 'protocol tokens))
(define-rule (begin-tx G recur) (list 'begin token) ()
  => (if (member token G) (error 'begin "already live: ~s" token)
         (effect (cons token G))))
(define-rule (end-tx G recur) (list (or 'commit 'abort) token) ()
  => (if (member token G) (effect (remove token G))
         (error 'end "missing transaction: ~s" token)))
(define-rule (empty G recur) '() () => (effect G))
(define-rule (sequence G recur) (list head tail ...)
  ([first <- G head 'protocol]
   [rest <- (term-value first) tail 'protocol])
  => rest)
(define protocol-rules (list begin-tx end-tx empty sequence))
(define (check-protocol program)
  (define result ((make-judgment protocol-rules) '() program 128))
  (unless (null? (term-value result)) (error 'protocol "unclosed transactions"))
  #t)

(module+ test
  (require rackunit)
  (check-true (check-protocol '((begin a) (begin b) (commit b) (abort a))))
  (check-exn #rx"missing transaction" (lambda () (check-protocol '((commit a)))))
  (check-exn #rx"missing transaction"
             (lambda () (check-protocol '((begin a) (commit a) (abort a)))))
  (check-exn #rx"unclosed transactions" (lambda () (check-protocol '((begin a))))))
