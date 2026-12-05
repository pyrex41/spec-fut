#lang racket
(require "diagnostics.rkt" "rollout-spec.rkt" racket/runtime-path)
(provide generate)
(define constants '(old candidate idle shadow))
(define (render x lang k)
  (define (r x) (render x lang k))
  (match x
    [(list op a b)
     (define operator (case lang [(lfe) (if (eq? op '=) "=:=" (~a op))]
                            [(maude) (case op [(-) "sd"] [(=) "=="] [else (~a op)])]
                            [(c) (if (eq? op '=) "==" (~a op))]))
     (cond [(eq? lang 'lfe) (format "(~a ~a ~a)" operator (r a) (r b))]
           [(equal? operator "sd") (format "sd(~a, ~a)" (r a) (r b))]
           [else (format "(~a ~a ~a)" (r a) operator (r b))])]
    ['true (case lang [(c) "1"] [(lfe) "'true"] [else "true"])]
    ['k (case lang [(maude) (~a k)] [else "k"])]
    [(? (lambda (x) (member x constants)))
     (case lang [(lfe) (format "'~a" x)] [(c) (string-upcase (~a x))] [else (~a x)])]
    [(? (lambda (x) (member x fields)))
     (case lang [(maude) (string-upcase (~a x))] [(c) (format "s->~a" x)] [else (~a x)])]
    [_ (~a x)]))

(define (generate dir [k 2] [rules policy])
  (unless (exact-positive-integer? k) (error 'rollout "expected positive threshold"))
  (make-directory* dir)
  (define (emit file body)
    (call-with-output-file (build-path dir file) #:exists 'replace body))
  (define (state target changes phase)
    (for/list ([field fields])
      (render (cond [(assoc field changes) => second]
                    [(and (eq? field 'phase) (not (eq? phase 'any))) phase]
                    [else field]) target k)))
  (emit "ledger_rollout.lfe"
    (lambda (o)
      (fprintf o "(defmodule ledger_rollout (export (new 1) (step 2)))\n(defun new (((tuple persisted evidence)) (tuple persisted 'idle 0 persisted evidence evidence)) ((persisted) (tuple persisted 'idle 0 persisted 0 0)))\n(defun step\n")
      (for ([row rules])
        (match-define (list ev phase guard changes command) row)
        (define rhs (state 'lfe changes phase))
        (define used (flatten (list guard (map second changes))))
        (define args (for/list ([f fields] [p (state 'lfe '() phase)])
                       (if (and (equal? p (~a f)) (not (member f used))
                                (not (member p rhs))) "_" p)))
        (fprintf o "  (((tuple ~a) ~a) (when ~a) (tuple '~a (tuple ~a)))\n"
                 (string-join args) (if (eq? ev 'upgrade) "(tuple 'upgrade k)" (format "'~a" ev))
                 (if (eq? ev 'upgrade) (format "(andalso (is_integer k) ~a)" (render guard 'lfe k)) (render guard 'lfe k))
                 command (string-join (state 'lfe changes phase))))
      (fprintf o "  ((s _) (tuple 'invalid s)))\n")))
  (emit "rollout.maude"
    (lambda (o)
      (fprintf o "mod ROLLOUT is\n protecting NAT .\n sorts Port Phase Ctl .\n ops old candidate : -> Port [ctor] .\n ops idle shadow : -> Phase [ctor] .\n op ctl : Port Phase Nat Port Nat Nat Bool -> Ctl [ctor] .\n vars ACTIVE PERSISTED : Port .\n var PHASE : Phase .\n vars REMAINING EVIDENCE THRESHOLD : Nat .\n var ABORTED : Bool .\n")
      (for ([row rules])
        (match-define (list ev phase guard changes command) row)
        (define (ctl changes marker)
          (format "ctl(~a, ~a)" (string-join (state 'maude changes phase) ", ") marker))
        (fprintf o " ~a [~a] : ~a => ~a~a .\n"
                 (if (eq? guard 'true) "rl" "crl") ev (ctl '() "ABORTED")
                 (ctl changes (if (eq? command 'close_shadow) "(ABORTED or (ACTIVE == old))" "ABORTED"))
                 (if (eq? guard 'true) "" (format " if ~a" (render guard 'maude k)))))
      (define initial "ctl(old, idle, 0, old, 0, 0, false)")
      (define promoted (format "ctl(candidate, idle, 0, candidate, ~a, ~a, false)" k k))
      (fprintf o "endm\nsearch [1] ~a =>* ctl(candidate, PHASE, REMAINING, PERSISTED, EVIDENCE, THRESHOLD, ABORTED) such that EVIDENCE < ~a = true .\n" initial k)
      (fprintf o "search [1] ~a =>* ~a .\n" initial promoted)
      (fprintf o "search [1] ~a =>* ctl(old, PHASE, REMAINING, PERSISTED, EVIDENCE, THRESHOLD, ABORTED) .\n" promoted)
      (fprintf o "search [1] ~a =>* ctl(candidate, idle, 0, candidate, ~a, ~a, true) .\nquit\n" initial k k)))
  (emit "rollout.h"
    (lambda (o)
      (fprintf o "enum { OLD, CANDIDATE }; enum { IDLE, SHADOW };\ntypedef struct { int active, phase, remaining, persisted, evidence, threshold; } Rollout;\n")
      (fprintf o "enum signal { ~a };\nenum command { invalid, ~a };\n"
               (string-join (map (compose ~a first) rules) ", ")
               (string-join (remove-duplicates (map (compose ~a last) rules)) ", "))
      (fprintf o "static enum command rollout_step(Rollout *s, enum signal ev, int k) {\n")
      (for ([row rules])
        (match-define (list ev phase guard changes command) row)
        (fprintf o "  if (ev == ~a && ~a && ~a) {\n    *s = (Rollout){ ~a };\n    return ~a;\n  }\n"
                 ev (if (eq? phase 'any) "1" (format "s->phase == ~a" (render phase 'c k)))
                 (render guard 'c k) (string-join (state 'c changes phase) ", ") command))
      (fprintf o "  return invalid;\n}\n"))))
(module+ main
  (run-cli "rollout" (lambda () (match (vector->list (current-command-line-arguments))
    [(list dir) (generate dir)] [(list dir k) (generate dir (string->number k))]))))
(module+ test
  (require rackunit)
  (define (valid? rules k)
    (define d (make-temporary-file "model~a" 'directory))
    (dynamic-wind void (lambda ()
      (generate d k rules)
      (parameterize ([current-directory d])
        (define out (open-output-string))
        (and (parameterize ([current-output-port out] [current-error-port out])
               (system* (find-executable-path "maude") "-no-banner" "-no-advise" "rollout.maude"))
             (equal? (regexp-match* #px"(?m:^No solution\\.|^Solution 1 )" (get-output-string out))
                     '("No solution." "Solution 1 " "No solution." "Solution 1 "))
             (not (regexp-match? #rx"Warning|Error" (get-output-string out))))))
      (lambda () (delete-directory/files d))))
  (for ([k '(1 2 5)]) (check-true (valid? policy k)))
  (define (mutate f) (for/list ([r policy]) (if (eq? (first r) 'shadow_promote) (f r) r)))
  (check-false (valid? (mutate (lambda (r) (list-set r 3 (remove '(persisted candidate) (fourth r))))) 2))
  (check-false (valid? (mutate (lambda (r) (list-set r 2 '(= remaining 2)))) 2)))
