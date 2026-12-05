#lang rosette
(require json racket/match racket/string racket/file rosette/solver/smt/z3)

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 10000)))
(require "diagnostics.rkt" "protocol-rules.rkt" "vc-scope.rkt" "core.rkt" "sequent.rkt" "ledger-rules.rkt" "multi-compiler.rkt")
(define derive-default (make-judgment ledger-rules))
(define derive derive-default)

(define (checked-transition row id [derive derive-default])
  (match-define (list* name guard b f output options) row)
  (parameterize ([current-transition name] [diagnostic-vars vars])
    (check-protocol (match options ['() default-effects] [(list effects) effects]))
    (check-fields name guard b f id derive)))

(define (check-fields name guard b f id derive)
  (define (checked source sort path)
    (define expr (term-value (with-diagnostics "sequent" "elaborate" (~s source) (fresh-vc (expect (derive path source 128) sort)))))
    (unless (concrete-tree? expr) (error 'core "expected a concrete expression tree"))
    (define value (term-value (expect (fresh-vc (eval-core expr vars path #:check? #t)) sort)))
    (values expr value))
  (with-diagnostics "core" "transition" (~s (list guard b f))
  (define-values (g enabled?) (checked guard 'bool domain))
  (define context (&& domain enabled?))
  (define (field expr limit)
    (define-values (tree value) (checked expr 'int context))
    (discharge context (<= 0 value limit) (list name expr))
    tree)
  (define nb (field b hi))
  (define nf (field f 1))
  (list id g nb nf)))

(define (reachable? clause)
  (define guard (second clause))
  (not (unsat? (fresh-vc (solve (assert (&& domain (term-value (eval-core guard vars)))))))))

(define (emit-clause clause)
  (match-define (list id g nb nf) clause)
  (define (c e) (render-core e 'c))
  (define (lfe e) (render-core e 'lfe))
  (list (format "  if (event == ~a && ~a) return (Result){~a, ~a, ~a};"
                id (c g) (c nb) (c nf) id)
        (format "  ((balance frozen ~a amount) (when ~a) (tuple ~a ~a ~a))"
                id (lfe g) (lfe nb) (lfe nf) id)))

(provide checked-transition make-judgment ledger-rules)

(define (compile-cli)
  (define-values (input out extra)
    (match (vector->list (current-command-line-arguments))
      [(list input out) (values input out (list))]
      [(list input out rules) (values input out (dynamic-require (path->complete-path rules) (quote rules)))]))
  (define spec (call-with-input-file input read-json))
  (if (hash? spec) (compile-multi spec out extra)
  (let ()
  (define judge (make-judgment (append extra ledger-rules)))
  (define clauses (filter reachable? (for/list ([row spec]
                                             [id (in-naturals)])
                                   (checked-transition row id judge))))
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
        (map second rendered) '("  ((balance frozen _ _) (tuple balance frozen -1)))")))))

(module+ main (run-cli "core" compile-cli))

(module+ test
  (require rackunit)
  ;; The right-hand subtraction is safe only after the left premise holds.
  (check-not-exn
   (lambda () (derive domain '("and" (">" "amount" 0) (">" ("-" "amount" 1) 0)) 8)))
  (check-exn #rx"cannot derive safety"
             (lambda () (checked-transition '("deposit" (">" "amount" 0)
                                      ("+" "balance" "amount") "frozen" "deposited") 0)))
  (check-exn #rx"expected bool" (lambda () (checked-transition '("bad" 1 0 0 "bad") 0)))
  (check-exn #rx"proof depth exhausted" (lambda () (derive domain '("+" 1 1) 1)))
  (check-false (reachable? (checked-transition '("dead" (">" 0 "balance") 0 0 "dead") 0))))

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
             (lambda () (checked-transition '("bad" #t ("unchecked") "frozen" "bad")
                                    0 unchecked-judge)))
  (define-rule (wrong-sort G recur) (list "wrong-sort") () => (term 'bool 7))
  (check-exn #rx"expected bool"
             (lambda () (checked-transition '("bad" ("wrong-sort") 0 0 "bad") 0
                                    (make-judgment (cons wrong-sort ledger-rules))))))

(module+ test
  (define-rule (ambient G recur) (list "ambient") ()
    => (begin (assume (<= (hash-ref vars "amount") 100)) (term 'int "amount")))
  (check-exn #rx"cannot derive safety"
             (lambda () (checked-transition '("bad" (">" "amount" 0) ("+" ("ambient") 1) 0 "bad")
                                            0 (make-judgment (cons ambient ledger-rules)))))
  (define live (checked-transition '("test" (">" "amount" 100) 1 0 "ok") 0))
  (check-true (fresh-vc (begin (assume (<= (hash-ref vars "amount") 100)) (reachable? live)))))

(module+ test
  (define-rule (nested-symbolic G recur) (list "nested-symbolic") ()
    => (term 'int (list "+" (if (> (hash-ref vars "balance") 0) "balance" "amount") 1)))
  (check-exn #rx"expected a concrete expression tree"
             (lambda () (checked-transition '("bad" #t ("nested-symbolic") 0 "bad") 0
                                            (make-judgment (cons nested-symbolic ledger-rules))))))
