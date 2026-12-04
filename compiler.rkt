#lang rosette
(require json racket/match racket/string racket/file rosette/solver/smt/z3)

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 10000)))
(require "core.rkt" "sequent.rkt" "ledger-rules.rkt")
(define derive-default (make-judgment ledger-rules))
(define derive derive-default)

(define (transition row id [derive derive-default])
  (match-define (list name guard b f output) row)
  (define (checked source sort path)
    (define expr (term-value (expect (derive path source 128) sort)))
    (define value (term-value (expect (eval-core expr vars path #:check? #t) sort)))
    (values expr value))
  (define-values (g enabled?) (checked guard 'bool domain))
  (define context (&& domain enabled?))
  (define (field expr limit)
    (define-values (tree value) (checked expr 'int context))
    (discharge context (<= 0 value limit) (list name expr))
    tree)
  (define nb (field b hi))
  (define nf (field f 1))
  (and (not (unsat? (solve (assert context)))) (list id g nb nf)))

(define (emit-clause clause)
  (match-define (list id g nb nf) clause)
  (define (c e) (render-core e 'c))
  (define (lfe e) (render-core e 'lfe))
  (list (format "  if (event == ~a && ~a) return (Result){~a, ~a, ~a};"
                id (c g) (c nb) (c nf) id)
        (format "  ((balance frozen ~a amount) (when ~a) (tuple ~a ~a ~a))"
                id (lfe g) (lfe nb) (lfe nf) id)))

(provide transition make-judgment ledger-rules)

(module+ main
  (define-values (input out extra)
    (match (vector->list (current-command-line-arguments))
      [(list input out) (values input out (list))]
      [(list input out rules) (values input out (dynamic-require (path->complete-path rules) (quote rules)))]))
  (define judge (make-judgment (append extra ledger-rules)))
  (define clauses (filter values (for/list ([row (call-with-input-file input read-json)]
                                             [id (in-naturals)])
                                   (transition row id judge))))
  (define rendered (map emit-clause clauses))
  (make-directory* out)
  (define (emit name prefix body suffix)
    (display-to-file (string-join (append prefix body suffix) "\n" #:after-last "\n")
                     (build-path out name) #:exists 'replace))
  (emit "kernel.c" '("#include <stdint.h>"
                     "typedef struct { int64_t balance, frozen, tag; } Result;"
                     "Result step(int64_t balance, int64_t frozen, int64_t event, int64_t amount) {")
        (map first rendered) '("  return (Result){balance, frozen, -1};" "}"))
  (emit "ledger_ref.lfe" '("(defmodule ledger_ref (export (step 4)))" "(defun step")
        (map second rendered) '("  ((balance frozen _ _) (tuple balance frozen -1)))")))

(module+ test
  (require rackunit)
  ;; The right-hand subtraction is safe only after the left premise holds.
  (check-not-exn
   (lambda () (derive domain '("and" (">" "amount" 0) (">" ("-" "amount" 1) 0)) 8)))
  (check-exn #rx"cannot derive safety"
             (lambda () (transition '("deposit" (">" "amount" 0)
                                      ("+" "balance" "amount") "frozen" "deposited") 0)))
  (check-exn #rx"expected bool" (lambda () (transition '("bad" 1 0 0 "bad") 0)))
  (check-exn #rx"proof depth exhausted" (lambda () (derive domain '("+" 1 1) 1)))
  (check-false (transition '("dead" (">" 0 "balance") 0 0 "dead") 0)))

(module+ test
  ;; Extend the judgment with a source operator elaborated through existing rules.
  (define-rule (positive G recur) (list "positive" x)
    ([predicate <- G (list ">" x 0) 'bool]) => predicate)
  (define extended (make-judgment (cons positive ledger-rules)))
  (check-exn #rx"no rule" (lambda () (derive domain '("positive" "amount") 8)))
  (check-equal? (extended domain '("positive" "amount") 8)
                (derive domain '(">" "amount" 0) 8)))

(module+ test
  ;; Even a trusted extension that skipped premises must submit well-typed,
  ;; overflow-safe core data for the transition's actual path condition.
  (define-rule (unchecked G recur) (list "unchecked") ()
    => (term 'int '("-" ("+" "balance" 1) 1)))
  (define unchecked-judge (make-judgment (cons unchecked ledger-rules)))
  (check-exn #rx"cannot derive safety"
             (lambda () (transition '("bad" #t ("unchecked") "frozen" "bad")
                                    0 unchecked-judge)))
  (define-rule (wrong-sort G recur) (list "wrong-sort") () => (term 'bool 7))
  (check-exn #rx"expected bool"
             (lambda () (transition '("bad" ("wrong-sort") 0 0 "bad") 0
                                    (make-judgment (cons wrong-sort ledger-rules))))))
