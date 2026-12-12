#lang racket
(require "supercompile.rkt" rackunit)
(define sample
  (program '(5) (hash 'discount '(- x (field 0)))
           '((filter (<= (field 0) x)) (map (call discount x)) (filter (<= 0 x)))
           '(fold (<= x (- 9223372036854775807 s)) (+ s x) x s)))
(module+ test
  (define a (specialize sample))
  (define body (artifact-residual a))
  (displayln body)
  (check-true (embeds? '(run 0) '(run (+ 0 x))))
  (check-equal? (generalize '(f x x) '(f y y)) '(f (hole 0) (hole 0)))
  (for ([xs '(() (0 5 6 7) (9223372036854775807 100) (4 8 9))])
    (check-equal? (dispatch a sample xs) (interpret sample xs)))
  (check-false (artifact-residual (specialize sample #:fuel 1)))
  (check-false (artifact-residual (specialize sample #:size 1)))
  (define changed (struct-copy program sample [fields '(1)]))
  (check-equal? (dispatch a changed '(3)) (interpret changed '(3)))
  (check-not-equal? (dispatch a changed '(3)) (dispatch a sample '(3)))
  (for ([bad (list 'reject '(recur s) '(recur (+ s x)) '(recur s x s))])
    (check-exn exn:fail? (lambda () (validate sample bad)))))

(module+ test
  (require "process-emit.rkt")
  (define swapped
    (match body
      [(list 'branch g (list 'branch h (list 'recur v a b) r) k)
       (list 'branch g (list 'branch h (list 'recur v b a) r) k)]))
  (check-exn #rx"inductive-step|cannot derive" (lambda () (validate sample swapped)))
  (check-exn exn:fail? (lambda () (specialize (struct-copy program sample [fields '()]))))
  (check-exn exn:fail? (lambda () (specialize (struct-copy program sample [functions (hash 'discount '(call discount x))]))))
  (check-exn exn:fail? (lambda () (validate sample '(branch x reject reject))))
  (check-true (andmap (lambda (tag) (and (assoc tag (artifact-graph a)) #t)) '(whistle fold)))
  (when (getenv "PROCESS_OUT") (emit a (getenv "PROCESS_OUT"))))
(module+ main
  (require "process-emit.rkt")
  (define a (time (specialize sample)))
  (time (emit a (vector-ref (current-command-line-arguments) 0))))
