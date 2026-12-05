#lang racket
(require "diagnostics.rkt" "../specs/rollout-spec.rkt" racket/runtime-path)
(provide generate)
(define constants '(old candidate idle shadow equiv migrate v1 v2))
(define (render x lang k)
  (define (r x) (render x lang k))
  (match x
    [(list op a b)
     (define operator (case lang [(erl) (case op [(=) "=:="] [(and) "andalso"] [else (~a op)])]
                            [(maude) (case op [(-) "sd"] [(=) "=="] [else (~a op)])]
                            [(c) (case op [(=) "=="] [(and) "&&"] [else (~a op)])]))
     (if (equal? operator "sd")
         (format "sd(~a, ~a)" (r a) (r b))
         (format "(~a ~a ~a)" (r a) operator (r b)))]
    ['true (case lang [(c) "1"] [else "true"])]
    ['k (case lang [(maude) (~a k)] [(erl) "K"] [else "k"])]
    [(? (lambda (x) (member x constants)))
     (case lang [(c) (string-upcase (~a x))] [else (~a x)])]
    [(? (lambda (x) (member x fields)))
     (case lang [(maude) (string-upcase (~a x))]
                [(erl) (string-titlecase (~a x))]
                [(c) (format "s->~a" x)])]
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
  (emit "ledger_rollout.erl"
    (lambda (o)
      (fprintf o "-module(ledger_rollout).\n-export([new/1, step/2]).\n\n")
      (fprintf o "new({Persisted, Evidence, Version}) ->\n  {Persisted, idle, 0, Persisted, Evidence, Evidence, equiv, Version};\n")
      (fprintf o "new({Persisted, Evidence}) ->\n  {Persisted, idle, 0, Persisted, Evidence, Evidence, equiv, v1};\n")
      (fprintf o "new(Persisted) ->\n  {Persisted, idle, 0, Persisted, 0, 0, equiv, v1}.\n\n")
      (fprintf o "step(S, {upgrade, equiv, K}) ->\n  step(S, {upgrade, K});\n")
      (fprintf o "step(S, {upgrade, migrate, K}) ->\n  step(S, {upgrade_migrate, K});\n")
      (for ([row rules])
        (match-define (list label ev phase guard changes command) row)
        (define rhs (state 'erl changes phase))
        (define used (flatten (list guard (map second changes))))
        (define args (for/list ([f fields] [p (state 'erl '() phase)])
                       (if (and (equal? p (string-titlecase (~a f)))
                                (not (member f used))
                                (not (member p rhs)))
                           "_" p)))
        (define ev-pat (if (memq ev '(upgrade upgrade_migrate))
                           (format "{~a, K}" ev)
                           (~a ev)))
        (define guard-str
          (cond [(memq ev '(upgrade upgrade_migrate))
                 (format " when (is_integer(K) andalso ~a)" (render guard 'erl k))]
                [(eq? guard 'true) ""]
                [else (format " when ~a" (render guard 'erl k))]))
        (fprintf o "step({~a}, ~a)~a ->\n  {~a, {~a}};\n"
                 (string-join args ", ") ev-pat guard-str
                 command (string-join rhs ", ")))
      (fprintf o "step(S, _) ->\n  {invalid, S}.\n")))
  (emit "rollout.maude"
    (lambda (o)
      (fprintf o "mod ROLLOUT is\n protecting NAT .\n sorts Port Phase Mode Version Ctl .\n ops old candidate : -> Port [ctor] .\n ops idle shadow : -> Phase [ctor] .\n ops equiv migrate : -> Mode [ctor] .\n ops v1 v2 : -> Version [ctor] .\n op ctl : Port Phase Nat Port Nat Nat Mode Version Bool -> Ctl [ctor] .\n vars ACTIVE PERSISTED : Port .\n var PHASE : Phase .\n vars REMAINING EVIDENCE THRESHOLD : Nat .\n var MODE : Mode .\n var VERSION : Version .\n var ABORTED : Bool .\n")
      (for ([row rules])
        (match-define (list label ev phase guard changes command) row)
        (define (ctl changes marker)
          (format "ctl(~a, ~a)" (string-join (state 'maude changes phase) ", ") marker))
        (fprintf o " ~a [~a] : ~a => ~a~a .\n"
                 (if (eq? guard 'true) "rl" "crl") label (ctl '() "ABORTED")
                 (ctl changes (if (eq? command 'close_shadow) "(ABORTED or ((ACTIVE == old) and (MODE == migrate)))" "ABORTED"))
                 (if (eq? guard 'true) "" (format " if ~a" (render guard 'maude k)))))
      (define initial "ctl(old, idle, 0, old, 0, 0, equiv, v1, false)")
      (define promoted (format "ctl(candidate, idle, 0, candidate, ~a, ~a, migrate, v2, false)" k k))
      (fprintf o "endm\nsearch [1] ~a =>* ctl(candidate, PHASE, REMAINING, PERSISTED, EVIDENCE, THRESHOLD, MODE, VERSION, ABORTED) such that EVIDENCE < ~a = true .\n" initial k)
      (fprintf o "search [1] ~a =>* ctl(candidate, idle, 0, candidate, ~a, ~a, equiv, v1, false) .\n" initial k k)
      (fprintf o "search [1] ~a =>* ~a .\n" initial promoted)
      (fprintf o "search [1] ~a =>* ctl(old, PHASE, REMAINING, PERSISTED, EVIDENCE, THRESHOLD, MODE, VERSION, ABORTED) .\n" promoted)
      (fprintf o "search [1] ~a =>* ctl(ACTIVE, PHASE, REMAINING, PERSISTED, EVIDENCE, THRESHOLD, MODE, v1, ABORTED) .\n" promoted)
      (fprintf o "search [1] ~a =>* ctl(candidate, idle, 0, candidate, ~a, ~a, migrate, v2, true) .\nquit\n" initial k k)))
  (emit "rollout.h"
    (lambda (o)
      (fprintf o "enum { OLD, CANDIDATE }; enum { IDLE, SHADOW }; enum { EQUIV, MIGRATE }; enum { V1, V2 };\ntypedef struct { int active, phase, remaining, persisted, evidence, threshold, mode, version; } Rollout;\n")
      (fprintf o "enum signal { ~a };\nenum command { invalid, ~a };\n"
               (string-join (remove-duplicates (map (compose ~a second) rules)) ", ")
               (string-join (remove-duplicates (map (compose ~a last) rules)) ", "))
      (fprintf o "static enum command rollout_step(Rollout *s, enum signal ev, int k) {\n")
      (for ([row rules])
        (match-define (list label ev phase guard changes command) row)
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
                     '("No solution." "Solution 1 " "Solution 1 " "No solution." "No solution." "Solution 1 "))
             (not (regexp-match? #rx"Warning|Error" (get-output-string out))))))
      (lambda () (delete-directory/files d))))
  (for ([k '(1 2 5)]) (check-true (valid? policy k)))
  (define (mutate f [label 'shadow_promote]) (for/list ([r policy]) (if (eq? (first r) label) (f r) r)))
  (check-false (valid? (mutate (lambda (r) (list-set r 4 (remove '(persisted candidate) (fifth r))))) 2))
  (check-false (valid? (mutate (lambda (r) (list-set r 3 '(= remaining 2)))) 2))
  (check-false (valid? (mutate (lambda (r) (list-set r 4 (remove '(version v2) (fifth r)))) 'migrate_promote) 2)))
