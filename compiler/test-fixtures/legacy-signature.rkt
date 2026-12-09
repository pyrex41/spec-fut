#lang racket/base
;; TEST-ONLY fixture (G1-04; G1-DESIGN Critic C5 places it under compiler/test-fixtures/).
;; Synthesizes the signature of the legacy two-array ledger from `accounts`, for
;; old-style test specs written before the signature block became required.
;; The trusted compiler/kir-sig.rkt has no such defaults. Never require this
;; module outside a `test` submodule.
(require racket/list)
(provide legacy-signature with-legacy-signature)

;; The signature as a jsexpr (symbol-keyed hasheq), exactly as read-json would
;; return the explicit block in specs/ledger.json for the same `accounts`.
(define (legacy-signature n)
  (hasheq 'state (list (hasheq 'name "balances" 'len n 'min 0 'max (sub1 (expt 2 63))
                               'diag "balance" 'conserved (hasheq 'delta "amount"))
                       (hasheq 'name "frozen" 'len n 'min 0 'max 1 'diag "frozen"))
          'selector (hasheq 'name "event")
          'input (list (hasheq 'name "from") (hasheq 'name "to")
                       (hasheq 'name "amount"))
          'output (hasheq 'tag (hasheq 'reject -1))
          'contracts (hasheq 'preserve 0 'credit 1 'debit -1)))

;; Adds the legacy signature to a spec that has none; an explicit one is kept.
(define (with-legacy-signature spec)
  (if (hash-has-key? spec 'signature) spec
      (hash-set spec 'signature (legacy-signature (hash-ref spec 'accounts)))))

(module+ test
  (require rackunit json racket/runtime-path "../kir-sig.rkt" "../diagnostics.rkt"
           (only-in "../kir-contracts.rkt" check-contracts! sig-conserved sig-contract-coefficient)
           (only-in "../spec-compat.rkt" check-spec-compat!))
  (define-runtime-path v1-path "../../specs/ledger.json")
  (define-runtime-path v2-path "../../specs/ledger-v2.json")
  (define (load p) (call-with-input-file p read-json))
  (define (strip spec) (hash-remove spec 'signature))

  (for ([p (list v1-path v2-path)])
    (define spec (load p))
    ;; The explicit signature is present and equals the fixture-synthesized one,
    ;; both as data and after validation.
    (check-true (hash-has-key? spec 'signature))
    (check-equal? (hash-ref spec 'signature) (legacy-signature (hash-ref spec 'accounts)))
    (check-equal? (parse-signature spec) (parse-signature (with-legacy-signature (strip spec))))
    (check-equal? (with-legacy-signature spec) spec)
    ;; Without it the spec is rejected with a diagnostic.
    (check-exn (lambda (e) (and (exn:diagnostic? e)
                                (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "missing")))
               (lambda () (parse-signature (strip spec))))
    (define s (parse-signature spec))
    (define n (hash-ref spec 'accounts))
    ;; Diag keys equal today's model keys (compiler.rkt:26-29): from/to/amount
    ;; plus balance<i> and frozen<i> for every account.
    (define today
      (for/fold ([m (hash "from" 0 "to" 0 "amount" 0)]) ([i (in-range n)])
        (hash-set (hash-set m (format "balance~a" i) 0) (format "frozen~a" i) 0)))
    (check-equal? (sort (sig-model-keys s) string<?) (sort (hash-keys today) string<?))
    (check-equal? (sort (sig-diag-keys s) string<?)
                  (sort (remove* '("from" "to" "amount") (hash-keys today)) string<?))
    ;; Domain equals today's (compiler.rkt:30-32): cells 0..hi / 0..1, inputs int64.
    (check-equal? (remove-duplicates (map cdr (sig-cell-bounds s)))
                  (list (list 0 int64-max) (list 0 1)))
    (check-equal? (sig-input-bounds s)
                  (for/list ([x '("from" "to" "amount")]) (list x int64-min int64-max)))
    ;; Word layout equals the frame's word order (the 4fa3461 platform.h:7-8
    ;; fields b[N] f[N] e from to a in, b[N] f[N] tag out; oracle.rkt frame
    ;; order), so the wire bytes are unchanged by the flat-word ABI (G1-14).
    (define cells (lambda (w) (for/list ([i (in-range n)]) (list w i))))
    (check-equal? (sig-in-words s)
                  (append (cells "balances") (cells "frozen")
                          '(("event" #f) ("from" #f) ("to" #f) ("amount" #f))))
    (check-equal? (sig-out-words s) (append (cells "balances") (cells "frozen") '((#f #f))))
    ;; Named state columns pick today's row[2]/row[3] (compiler.rkt:50).
    (for ([row (hash-ref spec 'transitions)])
      (check-equal? (sig-row-columns s row)
                    (list (cons "balances" (third row)) (cons "frozen" (fourth row))))
      (check-equal? (sig-row-contract s row) (fifth row))
      (check-equal? (sig-row-effects s row) (sixth row)))
    ;; The contract table reproduces today's preserve/credit/debit (compiler.rkt:60-63).
    ;; The table's rules are kir-contracts.rkt's since G2-37; it accepts the spec.
    (check-not-exn (lambda () (check-contracts! s (hash-ref spec 'transitions))))
    (check-equal? (sig-contracts s) (hasheq 'credit 1 'debit -1 'preserve 0))
    (check-equal? (for/list ([c '("credit" "debit" "preserve")]) (sig-contract-coefficient s c))
                  '(1 -1 0))
    (check-equal? (sig-field-delta (sig-conserved s)) "amount")
    ;; G2-13: a G1 spec's sig has empty G2 slots (no types, outputs, ports or
    ;; assumes; every field and port untyped), so it is the G1 parse unchanged.
    (check-equal? (list (sig-types s) (sig-outputs s) (sig-reject-values s) (sig-ports s) (sig-assumes s))
                  (list (hasheq) '() (hasheq) '() '()))
    (check-equal? (map sig-field-type (sig-fields s)) '(#f #f))
    (check-equal? (map sig-port-type (cons (sig-selector s) (sig-inputs s))) '(#f #f #f #f))
    ;; len != accounts is rejected (control: len 5, accounts 4). Since G2-13
    ;; per-field lengths may differ, so the signature parses and the rejection
    ;; is the alias check's (G2-07, spec-compat.rkt; kir-verify calls it).
    (define bad (hash-set spec 'signature
                          (hash-set (legacy-signature 4) 'state
                                    (list-update (hash-ref (legacy-signature 4) 'state) 0
                                                 (lambda (h) (hash-set h 'len 5))))))
    (define bad-sig (parse-signature bad))
    (check-equal? (map sig-field-len (sig-fields bad-sig)) '(5 4))
    (check-exn (lambda (e) (and (exn:diagnostic? e)
                                (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "accounts")))
               (lambda () (check-spec-compat! bad bad-sig))))

  ;; The single-account fixture used by compiler.rkt's tests validates.
  (check-equal? (sig-diag-keys (parse-signature
                                (with-legacy-signature
                                 (hasheq 'accounts 1
                                         'transitions (list (list "nop" #t "balances" "frozen" "preserve" '()))))))
                '("balance0" "frozen0")))
