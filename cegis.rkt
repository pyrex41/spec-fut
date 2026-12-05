#lang racket
(require json racket/runtime-path)
(define-runtime-path compiler "compiler.rkt")
(define-runtime-path layout "layout.rkt")
;; A proposer reads {diagnostic,spec} and returns one replacement spec as JSON.
(define (invoke executable args input)
  (define out (open-output-string))
  (define err (open-output-string))
  (define status
    (parameterize ([current-input-port (open-input-string input)]
                   [current-output-port out] [current-error-port err])
      (apply system*/exit-code executable args)))
  (values status (get-output-string out) (get-output-string err)))
(define (mock spec diagnostic)
  (match (hash-ref diagnostic 'stage)
    ["layout"
     (hash-set spec 'minViewport (+ (* 2 (hash-ref spec 'padding))
                                    (apply + (hash-ref spec 'buttons)) (hash-ref spec 'minGap)))]
    [stage
     (for/list ([row spec])
       (if (equal? (first row) (hash-ref diagnostic 'transition))
           (match stage
             ["core"
              (define m (hash-ref diagnostic 'model))
              (unless (> (+ (hash-ref m 'balance) (hash-ref m 'amount)) (sub1 (expt 2 63)))
                (error 'mock "unrecognized counterexample"))
              (list-set row 1 (list "and" (second row)
                                    (list "<=" "amount" (list "-" (sub1 (expt 2 63)) "balance"))))]
             ["protocol"
              (list-set row 5 (append-map (match-lambda
                                            [(list "commit" id) (list (list "journal-sync" id) (list "commit" id))]
                                            [op (list op)]) (sixth row)))])
           row))]))
(define (search initial out policy limit proposer target)
  (unless (exact-positive-integer? limit) (error 'cegis "invalid iteration limit"))
  (make-directory* out)
  (define input (make-temporary-file "candidate~a.json"))
  (dynamic-wind void
    (lambda ()
      (let loop ([spec initial] [iteration 1])
        (call-with-output-file input #:exists 'truncate (lambda (p) (write-json spec p)))
        (define-values (status stdout stderr)
          (invoke (find-executable-path "racket")
                  (append (list target "--json" input (if (equal? target layout) (build-path out "checkout.css") out))
                          (if policy (list policy) '())) ""))
        (define diagnostic (string->jsexpr (if (zero? status) stdout stderr)))
        (cond [(and (zero? status) (eq? #t (hash-ref diagnostic 'ok)))
               (copy-file input (build-path out "verified.json") #t) iteration]
              [(= iteration limit) (error 'cegis "exhausted: ~a" stderr)]
              [else (loop (proposer spec diagnostic) (add1 iteration))])))
    (lambda () (delete-file input))))
(module+ main
  (define policy #f)
  (define target compiler)
  (define limit 4)
  (define propose mock)
  (command-line
   #:once-each
   [("--policy") path "Rule module" (set! policy path)]
   [("--layout") "Compile a layout" (set! target layout)]
   [("--max-iters") n "Iteration limit" (set! limit (string->number n))]
   [("--proposer") name "Offline proposer" (unless (equal? name "mock") (error 'cegis "unknown proposer"))]
   [("--proposer-cmd") exe "External proposer"
    (set! propose (lambda (s d)
                    (define-values (code out err)
                      (invoke (or (find-executable-path exe) (path->complete-path exe)) '() (jsexpr->string (hasheq 'spec s 'diagnostic d))))
                    (unless (zero? code) (error 'proposer "~a" err))
                    (string->jsexpr out)))]
   #:args (input output)
   (printf "verified after ~a iteration(s)\n"
           (search (call-with-input-file input read-json) output policy limit propose target))))
(module+ test
  (require rackunit)
  (define data (call-with-input-file "ledger-legacy.json" read-json))
  (define dir (make-temporary-file "cegis~a" 'directory))
  (dynamic-wind void (lambda ()
    (for ([row (list (list-set (first data) 1 '("positive-amount" "amount"))
                     (list-set (first data) 5 '(("begin" "tx") ("journal-append" "tx") ("commit" "tx"))))])
      (check-equal? (search (cons row (rest data)) dir "ledger-policy.rkt" 2 mock compiler) 2))
    (check-equal? (search (hash-set (call-with-input-file "checkout.json" read-json) 'minViewport 299)
                          dir #f 2 mock layout) 2))
    (lambda () (delete-directory/files dir))))
