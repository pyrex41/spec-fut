#lang racket/base
;; Shen bridge (G2S-04a; G2S-DESIGN §0.2, §2.4 item 1, §2.6; G2S-R1; Rev1 C14).
;; tcb-report class: untrusted. Every Shen leg runs through here; no Shen result raises a status,
;; and every leg is re-judged by the G2S-R1 rule below.
;;
;; G2S-R1 verdict mapping, over (exit code, merged stdout+stderr, this run's sentinel nonce):
;;   unknown  the process was killed at its wall-clock bound, or the output says
;;            "maximum inferences" (an exhausted budget, SB-2) or g2s.unknown-guard;
;;   pass     exit 0, this run's nonce printed, and no "type error" text;
;;   reject   the output carries Shen's typing rejection "type error in rule N of F"
;;            (F, the rejecting definition, is returned). Loader mode exits 0 on a type error
;;            [V b-native/kernel-probe.out], so exit 0 with that text is never pass (SB-1);
;;   error    anything else: a crash, an undefined function, a missing nonce (SB-3).
;; The nonce is printed by the last form of the run (shen-run appends it), so an output that
;; lacks it did not reach the end of the run. A missing pinned toolchain is an exception, which
;; the callers report as UNKNOWN, never PASS. The shen binary: $SHEN_BIN, else shen-jit on PATH
;; (the flake's g2s check puts the pinned 43.7 one there; G2S-R3: the stale 43.4 build is never
;; evidence, and g2s-kx.rkt's version suite asserts 43.7).
;;
;;   (shen-run ARGS [#:timeout SECS]) -> (values verdict rejector output)
;;       ARGS are shen-jit `eval` arguments (-l FILE / -e EXPR); the sentinel form is appended.
;;   (shen-run/twice ARGS frame) -> (values verdict rejector output)
;;       runs twice; both runs must pass and give the same framed text (frame: output -> string),
;;       else error (a nondeterministic leg is never green).
(require racket/port racket/string)
(provide shen-bin run-bounded nonce verdict-of shen-run shen-run/twice)

(define (shen-bin)
  (or (getenv "SHEN_BIN")
      (let ([p (find-executable-path "shen-jit")]) (and p (path->string p)))
      (error 'shen-bridge "no shen-jit: set SHEN_BIN or run inside the g2s check (UNKNOWN, never PASS)")))

;; run a program with a wall-clock bound; -> (values exit-code-or-'timeout output). stdout (with
;; stderr merged) is drained on a thread so a process that never exits is still killed at `secs`.
(define (run-bounded exe args secs)
  (define-values (sp out in err) (apply subprocess #f #f 'stdout exe args))
  (close-output-port in)
  (define o-box (box ""))
  (define reader (thread (lambda () (set-box! o-box (port->string out)))))
  (define done (sync/timeout secs sp))
  ;; the marker lets g2s-kx's parallel runner tell a wall-clock kill (load) from a real verdict
  (unless done (subprocess-kill sp #t) (eprintf "SHEN-BOUND-TIMEOUT ~a ~as\n" exe secs))
  (subprocess-wait sp)
  ;; a descendant still holding the pipe must not hang the check either
  (unless (sync/timeout 10 reader) (kill-thread reader))
  (close-input-port out)
  (values (if done (subprocess-status sp) 'timeout) (unbox o-box)))

(define (nonce) (format "g2s-sentinel-~a-~a" (current-milliseconds) (random 1000000000)))

;; -> (values verdict rejector): verdict pass | reject | error | unknown; rejector is the
;; definition named by the type error (a symbol) for reject, else #f
(define (verdict-of code out sentinel)
  (define te (regexp-match #rx"type error in rule [0-9]+ of ([^ \n\r]+)" out))
  (cond
    [(or (eq? code 'timeout) (regexp-match? #rx"maximum inferences|g2s[.]unknown-guard" out)) (values 'unknown #f)]
    [(and (eqv? code 0) (string-contains? out sentinel) (not (regexp-match? #rx"type error" out))) (values 'pass #f)]
    [te (values 'reject (string->symbol (cadr te)))]
    [else (values 'error #f)]))

;; Bounds (generous for a loaded builder): a KX module types in seconds, the closed C7 excerpt and
;; the int64 differential in well under a minute.
(define (shen-run args #:timeout [secs 600])
  (define s (nonce))
  (define-values (code out) (run-bounded (shen-bin) (append (cons "eval" args) (list "-e" (format "(print ~a)" s))) secs))
  (define-values (v who) (verdict-of code out s))
  (values v who out))

(define (shen-run/twice args frame #:timeout [secs 600])
  (define-values (v1 w1 o1) (shen-run args #:timeout secs))
  (define-values (v2 w2 o2) (shen-run args #:timeout secs))
  (cond [(not (eq? v1 'pass)) (values v1 w1 o1)]
        [(not (eq? v2 'pass)) (values v2 w2 o2)]
        [(equal? (frame o1) (frame o2)) (values 'pass #f o1)]
        [else (values 'error #f (string-append "shen-bridge: the two runs differ\n" o1 "\n----\n" o2))]))

(module+ test
  (require rackunit)
  ;; G2S-R1 verdict mapping (no Shen needed); the live SB-1..3 runs are g2s-kx.rkt --suite bridge
  (define (v* . a) (call-with-values (lambda () (apply verdict-of a)) list))
  (check-equal? (v* 0 "ok\nS1\n" "S1") '(pass #f))
  (check-equal? (v* 0 "type error in rule 1 of f\nS1" "S1") '(reject f))                 ; SB-1: exit 0 is not pass
  (check-equal? (v* 1 "shen-jit: uncaught error: type error in rule 2 of g2s.op.o\n" "S1") '(reject g2s.op.o))
  (check-equal? (v* 0 "ok\n" "S1") '(error #f))                                          ; SB-3: no sentinel
  (check-equal? (v* 0 "ok\nS2\n" "S1") '(error #f))                                      ; SB-3: another run's sentinel
  (check-equal? (v* 1 "maximum inferences exceeded" "S1") '(unknown #f))                ; SB-2
  (check-equal? (v* 0 "maximum inferences exceeded\nS1" "S1") '(unknown #f))            ; SB-2 even at exit 0
  (check-equal? (v* 1 "g2s.unknown-guard: t255" "S1") '(unknown #f))
  (check-equal? (v* 'timeout "type error in rule 1 of f" "S1") '(unknown #f))            ; killed: never a rejection
  (check-equal? (v* 1 "S1" "S1") '(error #f))
  (check-equal? (v* 1 "uncaught error: undefined function zork\n" "S1") '(error #f))      ; a crash is not a rejection
  ;; the bound kills a process that never exits (and is not fooled by its open stdout)
  ;; (/bin/sh exists in the nix build sandbox; the loop is a shell builtin, no coreutils needed)
  (let ([sh (or (find-executable-path "sh") (string->path "/bin/sh"))])
    (define t0 (current-inexact-milliseconds))
    (define-values (code out) (run-bounded sh (list "-c" "echo started; while :; do :; done") 1))
    (check-eq? code 'timeout)
    (check-true (< (- (current-inexact-milliseconds) t0) 15000))
    (define-values (code2 out2) (run-bounded sh (list "-c" "echo hi") 10))
    (check-equal? (list code2 out2) '(0 "hi\n")))
  (check-not-equal? (nonce) (nonce)))
