#lang racket
(require json racket/runtime-path)
(define-runtime-path compiler "compiler.rkt")
(define-runtime-path layout "layout.rkt")
(define-runtime-path q-compiler "q-compiler.rkt")
(define-runtime-path default-q-schema "q-schema.json")

;; A proposer reads {diagnostic,spec} and returns one replacement spec as JSON.
(define (invoke executable args input)
  (define out (open-output-string))
  (define err (open-output-string))
  (define status
    (parameterize ([current-input-port (open-input-string input)]
                   [current-output-port out] [current-error-port err])
      (apply system*/exit-code executable args)))
  (values status (get-output-string out) (get-output-string err)))

(define (inject-tenant-filter ast)
  (define tpred '("=" "tenant_id" ("param" "tenant_id" "int")))
  (match ast
    [(list "project" cols (list "filter" pred rel))
     (list "project" cols (list "filter" (list "and" tpred pred) rel))]
    [(list "project" cols (list "scan" tbl))
     (list "project" cols (list "filter" tpred (list "scan" tbl)))]
    [(list "filter" pred rel)
     (list "filter" (list "and" tpred pred) rel)]
    [(list "scan" tbl)
     (list "filter" tpred (list "scan" tbl))]
    [other (list "filter" tpred other)]))

(define (repair-query-opt q-entry)
  (define spec-ast (hash-ref q-entry 'spec))
  (define opt-ast (hash-ref q-entry 'opt))
  (cond
    ;; Missing distinct on a join/projection rewrite
    [(and (pair? spec-ast) (equal? (first spec-ast) "distinct")
          (not (and (pair? opt-ast) (equal? (first opt-ast) "distinct"))))
     (hash-set q-entry 'opt (list "distinct" opt-ast))]
    ;; Dropped filter predicate in opt -> reconstruct valid nested-filter rewrite from spec
    [(match spec-ast
       [(list "project" cols (list "filter" (list "and" p1 p2) rel))
        (hash-set q-entry 'opt
                  (list "project" cols (list "filter" p2 (list "filter" p1 rel))))]
       [_ #f])
     => values]
    [else (hash-set q-entry 'opt spec-ast)]))

(define (mock spec diagnostic)
  (match (hash-ref diagnostic 'stage)
    ["layout"
     (hash-set spec 'minViewport (+ (* 2 (hash-ref spec 'padding))
                                    (apply + (hash-ref spec 'buttons)) (hash-ref spec 'minGap)))]
    ["query-sequent"
     (unless (equal? (hash-ref diagnostic 'rule) "tenant-isolation")
       (error 'mock "unsupported query-sequent rule: ~a" (hash-ref diagnostic 'rule)))
     (define m (hash-ref diagnostic 'model))
     (define leaking (hash-ref m 'leaking_tables '()))
     (when (null? leaking)
       (error 'mock "expected concrete leaking_tables counterexample"))
     (define target-name (hash-ref diagnostic 'transition))
     (hash-set spec 'queries
               (for/list ([q (hash-ref spec 'queries)])
                 (if (equal? (hash-ref q 'name) target-name)
                     (hash-set q 'spec (inject-tenant-filter (hash-ref q 'spec)))
                     q)))]
    ["query-equiv"
     (define m (hash-ref diagnostic 'model))
     (define tables (hash-ref m 'tables (hash)))
     (define has-live-row?
       (for/or ([(_ rows) (in-hash tables)])
         (and (list? rows) (pair? rows)
              (andmap (lambda (r) (> (hash-ref r '_mult 0) 0)) rows))))
     (unless has-live-row?
       (error 'mock "expected concrete non-empty counterexample database"))
     (define target-name (hash-ref diagnostic 'transition))
     (hash-set spec 'queries
               (for/list ([q (hash-ref spec 'queries)])
                 (if (equal? (hash-ref q 'name) target-name)
                     (repair-query-opt q)
                     q)))]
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
  (define eff-policy
    (if (and (equal? target q-compiler) (not policy))
        (path->string default-q-schema)
        policy))
  (dynamic-wind void
    (lambda ()
      (let loop ([spec initial] [iteration 1])
        (call-with-output-file input #:exists 'truncate (lambda (p) (write-json spec p)))
        (define-values (status stdout stderr)
          (invoke (find-executable-path "racket")
                  (append (list target "--json" input (if (equal? target layout) (build-path out "checkout.css") out))
                          (if eff-policy (list eff-policy) '())) ""))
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
   [("--schema") path "Query schema JSON (for --query mode)" (set! policy path)]
   [("--layout") "Compile a layout" (set! target layout)]
   [("--query") "Compile and verify Q-IR queries" (set! target q-compiler)]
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
    ;; Existing Milestone 1-3 CEGIS regressions (overflow, protocol, layout)
    (for ([row (list (list-set (first data) 1 '("positive-amount" "amount"))
                     (list-set (first data) 5 '(("begin" "tx") ("journal-append" "tx") ("commit" "tx"))))])
      (check-equal? (search (cons row (rest data)) dir "ledger-policy.rkt" 2 mock compiler) 2))
    (check-equal? (search (hash-set (call-with-input-file "checkout.json" read-json) 'minViewport 299)
                          dir #f 2 mock layout) 2)

    ;; Milestone 4 Q-IR CEGIS Loop 1: Tenant-Leak Repair
    ;; list_unfrozen_accounts omits tenant_id = $tenant_id -> Rule:Tenant-Isolation emits leaking rows -> repaired in 2 iters
    (define tenant-leak-spec
      (hasheq 'queries
              (list (hasheq 'name "list_unfrozen_accounts"
                            'scope "tenant"
                            'params '(("tenant_id" "int"))
                            'spec '("project" ("id" "balance")
                                     ("filter" ("=" "frozen" 0)
                                       ("scan" "accounts")))))))
    (check-equal? (search tenant-leak-spec dir "q-schema.json" 2 mock q-compiler) 2)

    ;; Milestone 4 Q-IR CEGIS Loop 2: Cosette Query-Optimization Equivalence Repair
    ;; 2a) opt drops `distinct` on a join -> verify-q-equiv emits concrete counterexample -> repaired in 2 iters
    (define q-data (call-with-input-file "queries.json" read-json))
    (define outgoing-q
      (findf (lambda (q) (equal? (hash-ref q 'name) "outgoing_transfers_for_active"))
             (hash-ref q-data 'queries)))
    (define dropped-distinct-opt (second (hash-ref outgoing-q 'opt)))
    (define bad-distinct-spec
      (hasheq 'queries (list (hash-set outgoing-q 'opt dropped-distinct-opt))))
    (check-equal? (search bad-distinct-spec dir "q-schema.json" 2 mock q-compiler) 2)

    ;; 2b) opt drops a valid filter predicate -> verify-q-equiv emits concrete counterexample -> repaired in 2 iters
    (define unfrozen-q
      (findf (lambda (q) (equal? (hash-ref q 'name) "list_unfrozen_accounts"))
             (hash-ref q-data 'queries)))
    (define bad-pred-spec
      (hasheq 'queries
              (list (hash-set unfrozen-q 'opt
                              '("project" ("id" "balance")
                                 ("filter" ("=" "tenant_id" ("param" "tenant_id" "int"))
                                   ("scan" "accounts")))))))
    (check-equal? (search bad-pred-spec dir "q-schema.json" 2 mock q-compiler) 2))
    (lambda () (delete-directory/files dir))))
