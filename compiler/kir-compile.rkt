#lang rosette
;; The K-IR compile pipeline (G1-12; split out of compiler.rkt at G2-04, which is
;; now the untrusted CLI driver). Trusted: only the pipeline order is here.
;; Verify (kir-verify), specialize (kir-pe, untrusted) and translation-validate
;; (kir-tv) the residuals, then lower the validated residuals only. The residual
;; is the only backend: kernel.c is the C lowering of the step and valid
;; residuals (lower-c.rkt) plus the flat-word ABI adapter (abi.rkt), every symbol
;; static; kir_abi.h is the flat-word ABI header derived from the signature
;; (abi.rkt); <module>.erl is the Erlang lowering of the step residual
;; (lower-erl.rkt). Every artifact is computed in memory and returned, before
;; anything is written, so a rejection (TV, or a residual outside dispatch normal
;; form) writes nothing. Nothing here writes or prints. module-name has no
;; default (G2-09), and a spec that carries its own `module` key must agree.
;; G2-15: a typed spec is first elaborated (kir-rules.rkt, support) into its
;; erased spec, every type's erasure is discharged by kir-erase-check, and the
;; pipeline runs on the erased spec, which is returned as `kir` (#f for an
;; untyped spec, which elaborates to itself).
(require rosette/solver/smt/z3
         "kir-rules.rkt" "kir-verify.rkt" "diagnostics.rkt" (only-in "kir-erase-check.rkt" erase-check)
         (only-in "kir-sig.rkt" parse-signature)
         (only-in "kir-pe.rkt" specialize pe-result-step pe-result-valid pe-result-erased)
         (only-in "kir-tv.rkt" translation-validate)
         (only-in "lower-erl.rkt" lower-erl)
         (only-in "lower-c.rkt" lower-c-function)
         (only-in "abi.rkt" abi-adapter-c abi-header-h))

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 10000)))

(provide kir-compile lower-kernel-c (struct-out compiled))

;; sig: the parsed signature. rows: the spec's transition rows. live, manifest:
;; kir-verify's. step, valid: the validated residuals. erased: kir-pe's log.
;; tv: translation-validate's summary. erl, kernel, header: the artifact texts.
(struct compiled (sig rows live manifest step valid erased tv erl kernel header kir))

;; timed: (stage thunk) -> the thunk's value; the driver's timing hook around
;; the 'specialize and 'translation-validation stages.
(define (kir-compile typed-spec module-name [extra '()] #:timed [timed (lambda (stage thunk) (thunk))])
  (unless (and (string? module-name) (regexp-match? #px"^[a-z][a-z0-9_]*$" module-name))
    (error 'core "invalid module name"))
  (unless (equal? (hash-ref typed-spec 'module module-name) module-name)
    (error 'core "--module ~a does not match the spec's module ~s" module-name (hash-ref typed-spec 'module)))
  (define spec (elaborate-spec typed-spec))
  (for-each erase-check (spec-erasures typed-spec))
  (define-values (all-clauses live manifest) (kir-verify spec (append extra kir-rules)))
  (define s (parse-signature spec))
  (define rows (hash-ref spec 'transitions))
  (define pe
    (timed 'specialize
           (lambda () (with-diagnostics "specialize" "partial-evaluation" 'null (specialize s all-clauses live)))))
  (define step (pe-result-step pe))
  (define valid (pe-result-valid pe))
  (define erased (pe-result-erased pe))
  (define tv
    (timed 'translation-validation
           (lambda () (translation-validate s rows all-clauses live manifest step valid erased))))
  (define erl (with-diagnostics "lower" "erlang" 'null (lower-erl step module-name)))
  (compiled s rows live manifest step valid erased tv erl (lower-kernel-c s step valid) (abi-header-h s)
            (and (not (eq? spec typed-spec)) spec)))

;; kernel.c from the validated residuals: kir_step and kir_valid (lower-c.rkt)
;; and the ABI adapter abi_valid / abi_step over them (abi.rkt).
;; worker/worker_app.c includes it and calls abi_valid and abi_step.
(define (lower-kernel-c s step valid)
  (string-append "#include <stdint.h>\n\n"
                 (lower-c-function step "kir_step" 'step) "\n"
                 (lower-c-function valid "kir_valid" 'predicate) "\n"
                 (abi-adapter-c s step valid "kir_step" "kir_valid")))
