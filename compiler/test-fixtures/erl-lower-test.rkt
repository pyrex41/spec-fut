#lang rosette
;; TEST-ONLY (G1-11b). The side-by-side Erlang lowering on the shipped specs, v1
;; and v2, through compile-ledger (the CLI's code path):
;;
;;  (1) <out>/pe/<module>.erl is written, is lower-erl of the step residual
;;      recorded in <out>/<module>.rir, and is byte-identical across two compiles;
;;  (2) its clause heads are pinned: one clause per transition id with the id
;;      literal at the selector position, per-clause `_` for unread parameters
;;      (the freeze row reads neither `to` nor `amount`, as the template's
;;      compiler.rkt per-clause `_` does today), and a whole-tuple catch-all;
;;  (3) the legacy template output in <out> is untouched (still the emit-old pin
;;      checked by tv-test.rkt) and differs from the pe module.
;;
;; erlc -Werror and the 10000-case oracle replay of the pe module run in the
;; ledger check (checks/check-ledger.sh); the kir check has no Erlang.
;; It names ledger rows, so it lives under test-fixtures/ (lower-erl.rkt stays
;; app-neutral). Never require it outside a `test` submodule.
(module+ test
  (require rackunit json racket/runtime-path racket/list racket/string racket/file racket/port
           "../compiler.rkt" "../residual.rkt" "../lower-erl.rkt"
           (only-in "../../specs/ledger-policy.rkt" rules))
  (current-bitwidth #f)

  (define-runtime-path v1-path "../../specs/ledger.json")
  (define-runtime-path v2-path "../../specs/ledger-v2.json")
  (define (load p) (call-with-input-file p read-json))
  (define tmp (make-temporary-directory "g1-11b-erl~a"))
  (define (compile-quietly spec dir)
    (with-output-to-string (lambda () (compile-ledger spec dir rules))))

  ;; Rows: deposit (0) reads to/amount, withdraw (1) from/amount, transfer (2) all
  ;; three, freeze (3) from only. Words: w0-w3 balances, w4-w7 frozen, w8 event,
  ;; w9 from, w10 to, w11 amount.
  (define expected-heads
    '("step({W0,W1,W2,W3},{W4,W5,W6,W7},0,_,W10,W11) ->"
      "step({W0,W1,W2,W3},{W4,W5,W6,W7},1,W9,_,W11) ->"
      "step({W0,W1,W2,W3},{W4,W5,W6,W7},2,W9,W10,W11) ->"
      "step({W0,W1,W2,W3},{W4,W5,W6,W7},3,W9,_,_) ->"
      "step(Arg0,Arg1,_,_,_,_) ->"))

  (for ([spec-path (list v1-path v2-path)] [dir (list tmp (build-path tmp "v2"))])
    (define spec (load spec-path))
    (define label (path->string spec-path))
    (define module-name (hash-ref spec 'module "ledger_ref"))
    (check-equal? (compile-quietly spec dir) "" (format "~a: compile-ledger prints nothing" label))
    (define pe-file (build-path dir "pe" (string-append module-name ".erl")))
    (check-true (file-exists? pe-file) (format "~a: pe module written" label))
    (define text (file->string pe-file))
    ;; (1) lower-erl of the recorded step residual
    (define step
      (parameterize ([read-accept-reader #f] [read-accept-lang #f])
        (sexp->prog (call-with-input-file (build-path dir (string-append module-name ".rir")) read))))
    (check-equal? (prog-name step) 'step)
    (check-equal? (lower-erl step module-name) text (format "~a: pe module = lower-erl(.rir step)" label))
    (check-true (string-prefix? text (format "-module(~a).\n-export([step/6]).\n\n" module-name)))
    ;; (2)
    (check-equal? (filter (lambda (l) (string-prefix? l "step(")) (string-split text "\n")) expected-heads
                  (format "~a: clause heads" label))
    (check-true (string-suffix? text "step(Arg0,Arg1,_,_,_,_) ->\n    {Arg0,Arg1,-1}.\n")
                (format "~a: whole-tuple catch-all returns the state and the reject tag" label))
    ;; (3)
    (define legacy (file->string (build-path dir (string-append module-name ".erl"))))
    (check-not-equal? legacy text)
    ;; (1) determinism: a second compile writes the same bytes
    (define again (build-path tmp (format "again-~a" module-name)))
    (check-equal? (compile-quietly spec again) "")
    (check-equal? (file->string (build-path again "pe" (string-append module-name ".erl"))) text
                  (format "~a: pe module is deterministic" label)))

  (delete-directory/files tmp))
