#lang rosette
(require json racket/match racket/string racket/file rosette/solver/smt/z3
         "core.rkt" "sequent.rkt" "ledger-rules.rkt" "kir-verify.rkt"
         "diagnostics.rkt" "protocol-rules.rkt"
         (only-in "kir-sig.rkt" parse-signature)
         (only-in "kir-pe.rkt" specialize pe-result-step pe-result-valid pe-result-erased)
         (only-in "kir-tv.rkt" translation-validate)
         (only-in "residual.rkt" residual->string)
         (only-in "lower-erl.rkt" lower-erl)
         (only-in "lower-c.rkt" lower-c-function)
         (only-in "abi.rkt" abi-adapter-c abi-capacity-h))

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 10000)))

(provide compile-ledger checked-ledger make-judgment ledger-rules)

;; Unified N-account ledger verifier (1 <= accounts <= 64), now a thin shim over
;; kir-verify (G1-07): the spec's signature defines the proof domain, and the
;; returned clauses are the reachable rows' elaborated (id guard balances frozen)
;; ASTs in row order, exactly what the templates below and checks/oracle.rkt use.
;; A single-account ledger is simply {"accounts": 1, ...}.
(define (checked-ledger spec [extra '()])
  (define-values (clauses live manifest) (kir-verify spec (append extra ledger-rules)))
  (filter (lambda (clause) (memv (first clause) live)) clauses))

(define (elapsed-ms since) (inexact->exact (round (- (current-inexact-milliseconds) since))))

;; Verify, then specialize (kir-pe) and translation-validate (kir-tv) the
;; residual, then write the side artifacts and the templates. Every artifact goes
;; under `out` (checks run in a read-only store path), and nothing is printed: in
;; --json mode stdout stays the single JSON object run-cli writes. If TV rejects,
;; nothing is written. The emitted C/Erlang still come from the templates below
;; (G1-10); the residual is checked, recorded in <module>.rir and, side by side,
;; lowered to <out>/pe/<module>.erl (G1-11b), which only check-ledger.sh reads.
;;
;; #:backend 'pe (CLI `--backend pe`, side by side until G1-12, G1-11a): every
;; artifact goes under <out>/pe/ instead, nothing is written at the top level of
;; <out>, and the templates are not run. kernel.c is the C lowering of the
;; residuals (lower-c.rkt) plus the compatible ABI adapter (abi.rkt); its symbols
;; (kir_*, abi_*) are all static. worker/worker_app.c built with -DKIR_PE calls
;; abi_valid and abi_step. <module>.erl next to it is the same Erlang lowering
;; (G1-11b) the templates backend writes to <out>/pe/<module>.erl, byte for byte,
;; so both backends leave the one pe Erlang module check-ledger.sh replays.
(define (compile-ledger spec out [extra '()] #:backend [backend 'templates])
  (unless (memq backend '(templates pe)) (error 'core "unknown backend ~s" backend))
  (define-values (all-clauses live manifest) (kir-verify spec (append extra ledger-rules)))
  (define clauses (filter (lambda (clause) (memv (first clause) live)) all-clauses))
  (define n (hash-ref spec 'accounts))
  (define module-name (hash-ref spec 'module "ledger_ref"))
  (unless (regexp-match? #px"^[a-z][a-z0-9_]*$" module-name)
    (error 'core "invalid module name"))
  (define s (parse-signature spec))
  (define t-pe (current-inexact-milliseconds))
  (define pe (with-diagnostics "specialize" "partial-evaluation" 'null (specialize s all-clauses live)))
  (define pe-ms (elapsed-ms t-pe))
  (define t-tv (current-inexact-milliseconds))
  (define obligations
    (translation-validate s (hash-ref spec 'transitions) all-clauses live manifest
                          (pe-result-step pe) (pe-result-valid pe) (pe-result-erased pe)))
  (define tv-ms (elapsed-ms t-tv))
  ;; Side-by-side Erlang lowered from the validated step residual (G1-11b), into
  ;; <out>/pe/. Computed before anything is written, so a lowering rejection
  ;; (residual outside dispatch normal form) also writes nothing.
  (define pe-erl
    (with-diagnostics "lower" "erlang" 'null (lower-erl (pe-result-step pe) module-name)))
  ;; Lowered before anything is written, so a lowering failure writes nothing.
  (define lowered (and (eq? backend 'pe) (pe-artifacts s pe module-name pe-erl)))
  (define dir (if (eq? backend 'pe) (build-path out "pe") out))
  (make-directory* dir)
  (define (emit filename body)
    (display-to-file body (build-path dir filename) #:exists 'replace))
  (define (emit-json filename x)
    (call-with-output-file (build-path dir filename) #:exists 'replace
      (lambda (o) (write-json x o) (newline o))))
  (make-directory* (build-path dir "evidence"))
  (emit (string-append module-name ".rir")
        (string-append (residual->string (pe-result-step pe)) (residual->string (pe-result-valid pe))))
  (emit-json "evidence/obligations.json" obligations)
  ;; Templates backend: the side-by-side Erlang goes to <out>/pe/<module>.erl
  ;; (G1-11b). The pe backend writes the same bytes from `lowered`, into its dir.
  (unless lowered
    (make-directory* (build-path out "pe"))
    (emit (build-path "pe" (string-append module-name ".erl")) pe-erl))
  ;; Wall-clock timing: not deterministic, so it is kept apart from every other
  ;; artifact (a double-compile compare must skip this file).
  (emit-json "evidence/tv-time.json"
             (hasheq 'module module-name 'accounts n
                     'specialize_ms pe-ms 'translation_validation_ms tv-ms))
  (if lowered
      (for ([artifact lowered]) (emit (car artifact) (cdr artifact)))
      (emit-templates clauses n module-name emit)))

;; pe backend (G1-11a): C lowering of the residuals plus the ABI adapter, and
;; the Erlang lowering (G1-11b, computed by the caller) as <module>.erl.
;; -> list of (filename . contents).
(define (pe-artifacts s pe module-name erl)
  (define step (pe-result-step pe))
  (define valid (pe-result-valid pe))
  (list (cons "account_capacity.h" (abi-capacity-h s))
        (cons (string-append module-name ".erl") erl)
        (cons "kernel.c"
              (string-append "#include <stdint.h>\n\n"
                             (lower-c-function step "kir_step" 'step) "\n"
                             (lower-c-function valid "kir_valid" 'predicate) "\n"
                             (abi-adapter-c s step valid "kir_step" "kir_valid")))))

;; Template backend (unchanged output; deleted at G1-12).
(define (emit-templates clauses n module-name emit)
  (define (render e target) (render-core e target n))
  (emit "account_capacity.h" (format "#define NUM_ACCOUNTS ~a\n" n))
  (emit "kernel.c"
        (string-append
         (format "#include <stdint.h>\n#define NUM_ACCOUNTS ~a\ntypedef struct { int64_t cells[NUM_ACCOUNTS]; } AccountArray;\ntypedef struct { AccountArray balances, frozen; int64_t tag; } LedgerState;\nstatic inline AccountArray set_cell(AccountArray a, int64_t i, int64_t v) { a.cells[i] = v; return a; }\nLedgerState step(AccountArray balances, AccountArray frozen, int64_t event, int64_t from, int64_t to, int64_t amount) {\n" n)
         (apply string-append
                (for/list ([clause clauses])
                  (match-define (list id g b f) clause)
                  (format "  if (event == ~a && ~a) return (LedgerState){~a, ~a, ~a};\n"
                          id (render g 'c) (render b 'c) (render f 'c) id)))
         "  return (LedgerState){balances, frozen, -1};\n}\n"))
  (emit (string-append module-name ".erl")
        (string-append
         (format "-module(~a).\n-export([step/6]).\n\n" module-name)
         (apply string-append
                (for/list ([clause clauses])
                  (match-define (list id g b f) clause)
                  (define used (flatten (list g b f)))
                  (define (arg name) (if (member name used) (string-titlecase name) "_"))
                  (format "step(~a, ~a, ~a, ~a, ~a, ~a) when ~a ->\n  {~a, ~a, ~a};\n"
                          (arg "balances") (arg "frozen") id (arg "from") (arg "to") (arg "amount")
                          (render g 'erl) (render b 'erl) (render f 'erl) id)))
         "step(Balances, Frozen, _, _, _, _) ->\n  {Balances, Frozen, -1}.\n")))

(define (compile-cli)
  (define-values (backend args)
    (match (vector->list (current-command-line-arguments))
      [(list* "--backend" "pe" rest) (values 'pe rest)]
      [(list* "--backend" other _) (error 'core "unknown backend ~s (only pe)" other)]
      [args (values 'templates args)]))
  (define-values (input out extra)
    (match args
      [(list input out) (values input out '())]
      [(list input out rules)
       (values input out (dynamic-require (path->complete-path rules) 'rules))]))
  (define spec (call-with-input-file input read-json))
  (unless (hash? spec) (error 'core "ledger spec must be a JSON object with accounts and transitions"))
  (compile-ledger spec out extra #:backend backend))

(module+ main (run-cli "core" compile-cli))

(module+ test
  (require rackunit "test-fixtures/legacy-signature.rkt")
  ;; Old-style single-row specs get the required signature from the test-only
  ;; fixture (G1-04); kir-verify takes the proof domain from it (G1-07).
  (define (one-row row) (with-legacy-signature (hasheq 'accounts 1 'transitions (list row))))
  (define ok-effects default-effects)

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
