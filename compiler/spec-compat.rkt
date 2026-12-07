#lang racket/base
;; Spec compatibility aliases (G2-07; G2-DESIGN §2.1 and §8 F4). Untrusted, reject-only.
;;
;; G1 specs carry a top-level `accounts` key: the cell count, which had to equal
;; every state field's `len`. Since G2-07 the trusted compiler/kir-sig.rkt no
;; longer reads it: the frame comes from the per-field `len` alone. The key stays
;; accepted as an optional, deprecated alias so specs/ledger.json and
;; specs/ledger-v2.json keep their bytes, and this module checks it.
;;
;; Reject-only: check-spec-compat! returns (void) or raises a diagnostic. It never
;; supplies a value, a default or a rewritten spec, so nothing it does can make
;; a spec mean something different; it can only refuse one. That is why it is
;; outside the TCB (checks/tcb-report.sh classifies it untrusted).
;;
;; Rules, for a spec whose signature already parsed (s = (parse-signature spec)):
;;   absent  -> accepted (per-field `len` only);
;;   present -> an integer in 1..64 that equals the `len` of every state field.
(require "diagnostics.rkt" (only-in "kir-sig.rkt" sig-fields sig-field-len sig-field-name))
(provide check-spec-compat!)

(define (fail fmt . args)
  (parameterize ([current-stage "signature"] [current-rule "accounts"])
    (raise-diagnostic (apply format fmt args))))

;; spec: the jsexpr; s: its parsed signature.
(define (check-spec-compat! spec s)
  (when (hash-has-key? spec 'accounts)
    (define n (hash-ref spec 'accounts))
    (unless (and (exact-integer? n) (<= 1 n 64))
      (fail "accounts (deprecated alias of the per-field len) must be an integer in 1..64, got ~s" n))
    (for ([f (in-list (sig-fields s))] [i (in-naturals)])
      (unless (equal? (sig-field-len f) n)
        (fail "signature.state[~a] (~a) has len ~a but the deprecated alias accounts is ~a"
              i (sig-field-name f) (sig-field-len f) n))))
  (void))

(module+ test
  (require rackunit (only-in "kir-sig.rkt" parse-signature))
  (define (field name diag len [extra (hasheq)])
    (for/fold ([h (hasheq 'name name 'len len 'min 0 'max 7 'diag diag)])
              ([(k v) (in-hash extra)])
      (hash-set h k v)))
  (define (sig-of state)
    (hasheq 'state state
            'selector (hasheq 'name "op")
            'input (list (hasheq 'name "src") (hasheq 'name "qty"))
            'output (hasheq 'tag (hasheq 'reject -1))
            'contracts (hasheq 'keep 0 'grow 1 'shrink -1)))
  (define cxs (lambda (len) (field "xs" "x" len (hasheq 'conserved (hasheq 'delta "qty")))))
  (define (spec state rows [extra (hasheq)])
    (for/fold ([h (hasheq 'transitions rows 'signature (sig-of state))])
              ([(k v) (in-hash extra)])
      (hash-set h k v)))
  (define rows1 (list (list "nop" #t "xs" "keep" '())))
  (define rows2 (list (list "nop" #t "xs" "ys" "keep" '())))
  (define (check spec) (check-spec-compat! spec (parse-signature spec)))
  (define-syntax-rule (rejects body)
    (check-exn (lambda (e) (and (exn:diagnostic? e)
                                (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "signature")
                                (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "accounts")))
               (lambda () body)))

  ;; The G2-07 must-fail control (the G1-04 control, moved here from kir-sig):
  ;; accounts 4 and one field of len 5. kir-sig accepts the signature (one field,
  ;; len 5 in 1..64); the alias check rejects the spec.
  (define bad (spec (list (cxs 5)) rows1 (hasheq 'accounts 4)))
  (check-not-exn (lambda () (parse-signature bad)))
  (rejects (check bad))
  ;; Two fields sharing len 5, alias 4: rejected too.
  (rejects (check (spec (list (cxs 5) (field "ys" "y" 5)) rows2 (hasheq 'accounts 4))))
  ;; Range and type of the alias.
  (rejects (check (spec (list (cxs 2)) rows1 (hasheq 'accounts 0))))
  (rejects (check (spec (list (cxs 2)) rows1 (hasheq 'accounts 65))))
  (rejects (check (spec (list (cxs 2)) rows1 (hasheq 'accounts "2"))))
  (rejects (check (spec (list (cxs 2)) rows1 (hasheq 'accounts 2.0))))
  (rejects (check (spec (list (cxs 2)) rows1 (hasheq 'accounts 'null))))
  ;; Accepted: alias equal to every len, and alias absent.
  (check-equal? (check (spec (list (cxs 4) (field "ys" "y" 4)) rows2 (hasheq 'accounts 4))) (void))
  (check-equal? (check (spec (list (cxs 64)) rows1 (hasheq 'accounts 64))) (void))
  (check-equal? (check (spec (list (cxs 5)) rows1)) (void))
  ;; Reject-only: the spec is not changed and the signature does not depend on
  ;; the alias.
  (define ok (spec (list (cxs 4) (field "ys" "y" 4)) rows2 (hasheq 'accounts 4)))
  (check-equal? (parse-signature ok) (parse-signature (hash-remove ok 'accounts))))
