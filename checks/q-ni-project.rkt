#lang racket/base
;; G2-27 (F7; G2-DESIGN §3.9; PLAN S04): project non-interference over the declared context key,
;; on FG-shaped synthetic slice queries. Untrusted harness: it only drives q-compiler's entry point.
;;
;;   racket checks/q-ni-project.rkt SCHEMA SAFE-QUERIES LEAK-QUERIES
;;
;; Every SAFE entry must compile (policy, which for scope `project` is the non-interference proof
;; over the `project-key` column of each table). Every LEAK entry must be refused with the rule in
;; its "expect" and, for the isolation rule, a counterexample naming every table in "leaking".
;; Prints PROVED / REFUTED lines, one per entry, and "LEAK NOT FOUND <name>" or "NOT PROVED <name>"
;; on a failure; exit 0 only when every entry met its expectation. QM-17's catcher (q-mutants).
(require json racket/list racket/string
         "../compiler/q-schema.rkt" "../compiler/q-compiler.rkt" "../compiler/diagnostics.rkt")

(define (entries path) (hash-ref (call-with-input-file path read-json) 'queries))

(define (run schema-path safe-path leak-path)
  (define schema (load-q-schema schema-path))
  (define fails 0)
  (define (fail! fmt . args) (set! fails (add1 fails)) (displayln (apply format fmt args)))
  (for ([e (entries safe-path)])
    (define name (hash-ref e 'name))
    (with-handlers ([exn:diagnostic?
                     (lambda (x) (fail! "NOT PROVED ~a: ~a" name (hash-ref (exn:diagnostic-payload x) 'reason "")))])
      (compile-query-entry e schema)
      (printf "PROVED ~a (scope ~a)\n" name (hash-ref e 'scope))))
  (for ([e (entries leak-path)])
    (define name (hash-ref e 'name))
    (define want (hash-ref e 'expect))
    (define got
      (with-handlers ([exn:diagnostic? exn:diagnostic-payload])
        (compile-query-entry e schema)
        #f))
    (define leaking (if got (hash-ref (hash-ref got 'model (hash)) 'leaking_tables '()) '()))
    (cond
      [(not got) (fail! "LEAK NOT FOUND ~a" name)]
      [(not (and (equal? (hash-ref got 'rule) (hash-ref want 'rule))
                 (andmap (lambda (t) (member t leaking)) (hash-ref want 'leaking))))
       (fail! "LEAK MISREPORTED ~a: rule ~a, leaking ~a" name (hash-ref got 'rule) leaking)]
      [else (printf "REFUTED ~a: rule ~a, leaking [~a]\n" name (hash-ref got 'rule) (string-join leaking " "))]))
  (cond
    [(zero? fails) (displayln "PASS q-ni-project") 0]
    [else (printf "FAIL q-ni-project: ~a\n" fails) 1]))

(module+ main
  (define args (current-command-line-arguments))
  (unless (= (vector-length args) 3)
    (raise-user-error "usage: racket checks/q-ni-project.rkt SCHEMA SAFE-QUERIES LEAK-QUERIES"))
  (exit (run (vector-ref args 0) (vector-ref args 1) (vector-ref args 2))))
