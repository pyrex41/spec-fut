#lang rosette
;; The K-IR compiler CLI driver (G2-04: split from the trusted pipeline, which is
;; kir-compile.rkt). Untrusted: it runs kir-compile and writes what it returns,
;; byte for byte, plus the evidence that nothing reads back for soundness (the
;; .rir print of the validated residuals, evidence/obligations.json from
;; obligations-report.rkt, the timing). The fixtures re-check what it writes:
;; test-fixtures/tv-test.rkt (kernel.c and <module>.erl equal the lowerings of
;; the re-read .rir, byte for byte; obligations.json), erl-lower-test.rkt
;; (<module>.erl), pe-c-test.rkt (the file set, kir_abi.h, the built worker
;; against k-step), and the ledger goldens pin the behaviour.
;; It also keeps the legacy checked-ledger shim used by checks/oracle.rkt.
(require json racket/match racket/file
         "sequent.rkt" "kir-rules.rkt" "kir-verify.rkt" "kir-compile.rkt"
         "diagnostics.rkt" "protocol-rules.rkt" (only-in "kir-sig.rkt" sig-fields sig-field-len)
         (only-in "residual.rkt" residual->string) (only-in "obligations-report.rkt" obligations-report))

(provide compile-ledger lower-kernel-c checked-ledger make-judgment kir-rules elaborate-spec)

;; Unified N-account ledger verifier (1 <= accounts <= 64), now a thin shim over
;; kir-verify (G1-07): the spec's signature defines the proof domain, and the
;; returned clauses are the reachable rows' elaborated (id guard balances frozen)
;; ASTs in row order, exactly what checks/oracle.rkt uses.
;; A single-account ledger is simply {"accounts": 1, ...}.
(define (checked-ledger spec [extra '()])
  ;; G2-15: a typed spec is verified as its erased spec.
  (define-values (clauses live manifest) (kir-verify (elaborate-spec spec) (append extra kir-rules)))
  (filter (lambda (clause) (memv (first clause) live)) clauses))

;; Compile (kir-compile), then write every artifact under `out` (checks run in a
;; read-only store path). Nothing is printed: in --json mode stdout stays the
;; single JSON object run-cli writes. Everything, the evidence included, is
;; computed before anything is written, so a rejection writes nothing.
(define (compile-ledger spec out module-name [extra '()])
  (define ms (make-hasheq))
  (define (timed stage thunk)
    (define t0 (current-inexact-milliseconds))
    (begin0 (thunk)
            (hash-set! ms stage (inexact->exact (round (- (current-inexact-milliseconds) t0))))))
  (define c (kir-compile spec module-name extra #:timed timed))
  (define s (compiled-sig c))
  ;; The cell count for the timing record: the shared per-field len (G2-07; the
  ;; top-level alias, when present, equals it, checked by spec-compat.rkt).
  (define n (sig-field-len (car (sig-fields s))))
  (define rir (string-append (residual->string (compiled-step c)) (residual->string (compiled-valid c))))
  (define obligations
    (obligations-report s (compiled-rows c) (compiled-live c) (compiled-manifest c) (compiled-erased c)
                        (compiled-tv c) #:maps (if (compiled-kir c) (hash-ref (compiled-kir c) 'maps '()) '())))
  (define (emit filename body)
    (display-to-file body (build-path out filename) #:exists 'replace))
  (define (emit-json filename x)
    (call-with-output-file (build-path out filename) #:exists 'replace
      (lambda (o) (write-json x o) (newline o))))
  (make-directory* out)
  (make-directory* (build-path out "evidence"))
  (emit (string-append module-name ".rir") rir)
  (emit-json "evidence/obligations.json" obligations)
  ;; Wall-clock timing: not deterministic, so it is kept apart from every other
  ;; artifact (the double-compile compare in check-ledger.sh skips this file).
  (emit-json "evidence/tv-time.json"
             (hasheq 'module module-name 'accounts n
                     'specialize_ms (hash-ref ms 'specialize)
                     'translation_validation_ms (hash-ref ms 'translation-validation)))
  (emit "kir_abi.h" (compiled-header c))
  (emit "kernel.c" (compiled-kernel c))
  (emit (string-append module-name ".erl") (compiled-erl c))
  ;; G2-15: a typed spec's meaning, the erased spec, for review (G2-DESIGN §2.3).
  (when (compiled-kir c) (emit-json (string-append module-name ".kir.json") (compiled-kir c))))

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
