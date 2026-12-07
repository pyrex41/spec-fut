#lang rosette
(require json racket/match racket/string racket/file rosette/solver/smt/z3
         "sequent.rkt" "kir-rules.rkt" "kir-verify.rkt"
         "diagnostics.rkt" "protocol-rules.rkt"
         (only-in "kir-sig.rkt" parse-signature sig-fields sig-field-len)
         (only-in "kir-pe.rkt" specialize pe-result-step pe-result-valid pe-result-erased)
         (only-in "kir-tv.rkt" translation-validate)
         (only-in "residual.rkt" residual->string)
         (only-in "lower-erl.rkt" lower-erl)
         (only-in "lower-c.rkt" lower-c-function)
         (only-in "abi.rkt" abi-adapter-c abi-header-h))

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 10000)))

(provide compile-ledger lower-kernel-c checked-ledger make-judgment kir-rules)

;; Unified N-account ledger verifier (1 <= accounts <= 64), now a thin shim over
;; kir-verify (G1-07): the spec's signature defines the proof domain, and the
;; returned clauses are the reachable rows' elaborated (id guard balances frozen)
;; ASTs in row order, exactly what checks/oracle.rkt uses.
;; A single-account ledger is simply {"accounts": 1, ...}.
(define (checked-ledger spec [extra '()])
  (define-values (clauses live manifest) (kir-verify spec (append extra kir-rules)))
  (filter (lambda (clause) (memv (first clause) live)) clauses))

(define (elapsed-ms since) (inexact->exact (round (- (current-inexact-milliseconds) since))))

;; Verify, then specialize (kir-pe) and translation-validate (kir-tv) the
;; residual, then lower it and write every artifact. The residual is the only
;; backend (G1-12): kernel.c is the C lowering of the step and valid residuals
;; (lower-c.rkt) plus the flat-word ABI adapter (abi.rkt), every symbol static;
;; kir_abi.h is the flat-word ABI header derived from the signature
;; (abi.rkt, G1-14: ABI_* word macros and the InputFrame/OutputFrame word
;; arrays); <module>.erl is the Erlang lowering of the step residual, with its
;; abi/0 frame layout (lower-erl.rkt); <module>.rir is the
;; validated residuals' stable print; evidence/ holds the obligations manifest
;; and the timing. Every artifact goes under `out` (checks run in a read-only
;; store path), and nothing is printed: in --json mode stdout stays the single
;; JSON object run-cli writes. Everything is computed before anything is
;; written, so a rejection (TV, or a residual outside dispatch normal form)
;; writes nothing. module-name names <module>.erl/.rir and has no default (G2-09):
;; the CLI takes it from the required --module, and a spec that carries its own
;; `module` key must agree with it.
(define (compile-ledger spec out module-name [extra '()])
  (unless (and (string? module-name) (regexp-match? #px"^[a-z][a-z0-9_]*$" module-name))
    (error 'core "invalid module name"))
  (unless (equal? (hash-ref spec 'module module-name) module-name)
    (error 'core "--module ~a does not match the spec's module ~s" module-name (hash-ref spec 'module)))
  (define-values (all-clauses live manifest) (kir-verify spec (append extra kir-rules)))
  (define s (parse-signature spec))
  ;; The cell count for the timing record: the shared per-field len (G2-07; the
  ;; top-level alias, when present, equals it, checked by spec-compat.rkt).
  (define n (sig-field-len (car (sig-fields s))))
  (define t-pe (current-inexact-milliseconds))
  (define pe (with-diagnostics "specialize" "partial-evaluation" 'null (specialize s all-clauses live)))
  (define pe-ms (elapsed-ms t-pe))
  (define t-tv (current-inexact-milliseconds))
  (define obligations
    (translation-validate s (hash-ref spec 'transitions) all-clauses live manifest
                          (pe-result-step pe) (pe-result-valid pe) (pe-result-erased pe)))
  (define tv-ms (elapsed-ms t-tv))
  (define erl
    (with-diagnostics "lower" "erlang" 'null (lower-erl (pe-result-step pe) module-name)))
  (define kernel (lower-kernel-c s (pe-result-step pe) (pe-result-valid pe)))
  (define capacity (abi-header-h s))
  (make-directory* out)
  (define (emit filename body)
    (display-to-file body (build-path out filename) #:exists 'replace))
  (define (emit-json filename x)
    (call-with-output-file (build-path out filename) #:exists 'replace
      (lambda (o) (write-json x o) (newline o))))
  (make-directory* (build-path out "evidence"))
  (emit (string-append module-name ".rir")
        (string-append (residual->string (pe-result-step pe)) (residual->string (pe-result-valid pe))))
  (emit-json "evidence/obligations.json" obligations)
  ;; Wall-clock timing: not deterministic, so it is kept apart from every other
  ;; artifact (the double-compile compare in check-ledger.sh skips this file).
  (emit-json "evidence/tv-time.json"
             (hasheq 'module module-name 'accounts n
                     'specialize_ms pe-ms 'translation_validation_ms tv-ms))
  (emit "kir_abi.h" capacity)
  (emit "kernel.c" kernel)
  (emit (string-append module-name ".erl") erl))

;; kernel.c from the validated residuals: kir_step and kir_valid (lower-c.rkt)
;; and the ABI adapter abi_valid / abi_step over them (abi.rkt).
;; worker/worker_app.c includes it and calls abi_valid and abi_step.
(define (lower-kernel-c s step valid)
  (string-append "#include <stdint.h>\n\n"
                 (lower-c-function step "kir_step" 'step) "\n"
                 (lower-c-function valid "kir_valid" 'predicate) "\n"
                 (abi-adapter-c s step valid "kir_step" "kir_valid")))

(define (compile-args args) ; -> module input out rules-path-or-#f
  (match args
    [(list "--module" m input out) (values m input out #f)]
    [(list "--module" m input out rules) (values m input out rules)]
    [_ (error 'core "usage: compiler.rkt [--json] --module <name> <spec.json> <out-dir> [<rules.rkt>], got ~s" args)]))

(define (compile-cli)
  (define-values (module-name input out rules) (compile-args (vector->list (current-command-line-arguments))))
  (define extra (if rules (dynamic-require (path->complete-path rules) 'rules) '()))
  (define spec (call-with-input-file input read-json))
  (unless (hash? spec) (error 'core "ledger spec must be a JSON object with accounts and transitions"))
  (compile-ledger spec out module-name extra))

(module+ main (run-cli "core" compile-cli))

(module+ test
  (require rackunit "test-fixtures/legacy-signature.rkt")
  ;; Old-style single-row specs get the required signature from the test-only
  ;; fixture (G1-04); kir-verify takes the proof domain from it (G1-07).
  (define (one-row row) (with-legacy-signature (hasheq 'accounts 1 'transitions (list row))))
  (define ok-effects default-effects)

  ;; 0. The CLI's --module is required (G2-09): no default module name.
  (check-exn #rx"usage: compiler.rkt" (lambda () (compile-args '("s.json" "out" "r.rkt"))))
  (check-exn #rx"usage: compiler.rkt" (lambda () (compile-args '("s.json" "out"))))
  (check-exn #rx"usage: compiler.rkt" (lambda () (compile-args '("--module" "s.json" "out"))))
  (check-equal? (call-with-values (lambda () (compile-args '("--module" "m" "s.json" "out"))) list)
                '("m" "s.json" "out" #f))
  (check-equal? (call-with-values (lambda () (compile-args '("--module" "m" "s.json" "out" "r.rkt"))) list)
                '("m" "s.json" "out" "r.rkt"))
  ;; A bad or disagreeing module name is rejected before anything is verified or written.
  (check-exn #rx"invalid module name" (lambda () (compile-ledger (hasheq) "unused-out" "Bad")))
  (check-exn #rx"invalid module name" (lambda () (compile-ledger (hasheq) "unused-out" '())))
  (check-exn #rx"does not match the spec's module"
             (lambda () (compile-ledger (hasheq 'module "other") "unused-out" "mine")))
  (check-false (directory-exists? "unused-out"))

  ;; 1. Single-account ledger (accounts: 1) works natively through the unified N-account kernel
  (check-equal?
   (length (checked-ledger
            (one-row (list "deposit"
                           '("and" ("=" "to" 0) (">" "amount" 0)
                                   ("<=" "amount" ("-" 9223372036854775807 ("get" "balances" 0))))
                           '("set" "balances" 0 ("+" ("get" "balances" 0) "amount"))
                           "frozen" "credit" ok-effects))))
   1)

  ;; 2. Missing overflow guard fails safety
  (check-exn #rx"cannot derive safety"
             (lambda ()
               (checked-ledger
                (one-row (list "deposit"
                               '("and" ("=" "to" 0) (">" "amount" 0))
                               '("set" "balances" 0 ("+" ("get" "balances" 0) "amount"))
                               "frozen" "credit" ok-effects)))))

  ;; 3. Bad guard sort fails typing
  (check-exn #rx"expected bool"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" 1 "balances" "frozen" "preserve" ok-effects)))))

  ;; 4. Unreachable dead transition is filtered out
  (check-equal?
   (length (checked-ledger
            (one-row (list "dead" '(">" 0 ("get" "balances" 0)) "balances" "frozen" "preserve" ok-effects))))
   0)

  ;; 5. Custom rule extension elaborates cleanly through sequent judgment
  (define-rule (positive G recur) (list "positive" x)
    ([predicate <- G (list ">" x 0) 'bool]) => predicate)
  (check-not-exn
   (lambda ()
     (checked-ledger
      (one-row (list "deposit"
                     '("and" ("=" "to" 0) ("positive" "amount")
                             ("<=" "amount" ("-" 9223372036854775807 ("get" "balances" 0))))
                     '("set" "balances" 0 ("+" ("get" "balances" 0) "amount"))
                     "frozen" "credit" ok-effects))
      (list positive))))

  ;; 6. Unchecked custom rule cannot smuggle overflow, wrong sort, ambient assume, or symbolic AST past core
  (define-rule (unchecked G recur) (list "unchecked") ()
    => (term 'int '("-" ("+" ("get" "balances" 0) 1) 1)))
  (check-exn #rx"cannot derive safety"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" #t '("set" "balances" 0 ("unchecked")) "frozen" "preserve" ok-effects))
                (list unchecked))))

  (define-rule (wrong-sort G recur) (list "wrong-sort") () => (term 'bool 7))
  (check-exn #rx"expected bool"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" '("wrong-sort") "balances" "frozen" "preserve" ok-effects))
                (list wrong-sort))))

  (define-rule (ambient G recur) (list "ambient") ()
    => (begin (assume (<= (hash-ref (rule-vars) "amount") 100)) (term 'int "amount")))
  (check-exn #rx"cannot derive safety"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" '(">" "amount" 0)
                               '("set" "balances" 0 ("+" ("ambient") 1))
                               "frozen" "preserve" ok-effects))
                (list ambient))))

  (define-rule (nested-symbolic G recur) (list "nested-symbolic") ()
    => (term 'int (list "+" (if (> (hash-ref (rule-vars) "amount") 0) 1 2) 1)))
  (check-exn #rx"expected a concrete expression tree"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" #t
                               '("set" "balances" 0 ("nested-symbolic"))
                               "frozen" "preserve" ok-effects))
                (list nested-symbolic)))))
