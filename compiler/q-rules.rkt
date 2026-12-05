#lang rosette
(require racket/match
         "sequent.rkt"
         "diagnostics.rkt"
         "vc-scope.rkt"
         "q-schema.rkt"
         "q-core.rkt")

(provide schema-check
         no-pii-leak
         tenant-isolation
         check-query
         q-rules
         derive-query
         check-query-policy)

(define allowed-scopes '("tenant" "public" "analytics" "admin"))

(define-rule (schema-check G recur) (list 'schema-check ast schema params) ()
  => (let ([cols (with-diagnostics "query-sequent" "schema-check" (~s ast)
                   (fresh-vc (infer-q-schema ast schema params)))])
       (term 'q-cols cols)))

;; Rule:No-PII-Leak
;; Statically rejects projecting any pii-tagged column in public or analytics scope.
(define-rule (no-pii-leak G recur) (list 'no-pii-leak scope cols ast) ()
  => (begin
       (unless (member scope allowed-scopes)
         (parameterize ([current-stage "query-sequent"]
                        [current-rule "scope"]
                        [current-expr (~s ast)])
           (raise-diagnostic (format "unknown query scope: ~s" scope))))
       (when (member scope '("public" "analytics"))
         (define pii-cols
           (for/list ([c cols] #:when (col-has-tag? c "pii"))
             (q-col-name c)))
         (unless (null? pii-cols)
           (parameterize ([current-stage "query-sequent"]
                          [current-rule "no-pii-leak"]
                          [current-expr (~s ast)])
             (raise-diagnostic
              (format "query in ~a scope leaks PII column(s): ~a" scope pii-cols)
              (hasheq 'scope scope 'pii_columns pii-cols)))))
       (term 'q-pii-ok #t)))

;; Rule:Tenant-Isolation
;; Semantic non-interference via Rosette K-relation equivalence across DB_1 / DB_2.
(define-rule (tenant-isolation G recur) (list 'tenant-isolation scope ast schema params) ()
  => (begin
       (when (equal? scope "tenant")
         (verify-tenant-noninterference ast schema params))
       (term 'q-tenant-ok #t)))

(define-rule (check-query G recur) (list 'check-query scope ast schema params)
  ([cols <- G (list 'schema-check ast schema params) 'q-cols]
   [_pii <- G (list 'no-pii-leak scope (term-value cols) ast) 'q-pii-ok]
   [_iso <- G (list 'tenant-isolation scope ast schema params) 'q-tenant-ok])
  => (term 'q-verified (term-value cols)))

(define q-rules (list check-query schema-check no-pii-leak tenant-isolation))
(define derive-query (make-judgment q-rules))

(define (check-query-policy scope ast schema params)
  (term-value (expect (derive-query #t (list 'check-query scope ast schema params) 32) 'q-verified)))

(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path schema-path "../specs/q-schema.json")
  (define s (load-q-schema schema-path))
  (define tparams '(("tenant_id" "int")))

  ;; 1. Properly tenant-isolated query passes
  (define q-safe
    '(project ("id" "balance")
       (filter (and (= "tenant_id" (param "tenant_id" "int")) (= "frozen" 0))
               (scan "accounts"))))
  (check-not-exn (lambda () (check-query-policy "tenant" q-safe s tparams)))

  ;; 2. Missing tenant predicate is caught by Rule:Tenant-Isolation with concrete cross-tenant rows
  (define q-leak
    '(project ("id" "balance")
       (filter (= "frozen" 0) (scan "accounts"))))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "query-sequent")
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")
          (member "accounts" (hash-ref (hash-ref (exn:diagnostic-payload e) 'model) 'leaking_tables))))
   (lambda () (check-query-policy "tenant" q-leak s tparams)))

  ;; 3. Cross-tenant join leak (accounts filtered, transfers NOT tenant-matched) is caught
  (define q-join-leak
    '(project ("id" "amount")
       (join (filter (= "tenant_id" (param "tenant_id" "int")) (scan "accounts"))
             (scan "transfers")
             (= (col "l" "id") (col "r" "from_acct")))))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "query-sequent")
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")
          (member "transfers" (hash-ref (hash-ref (exn:diagnostic-payload e) 'model) 'leaking_tables))))
   (lambda () (check-query-policy "tenant" q-join-leak s tparams)))

  ;; 4. OR-bypass leak is caught by semantic non-interference
  (define q-or-leak
    '(project ("id" "balance")
       (filter (or (= "tenant_id" (param "tenant_id" "int")) (= "frozen" 0))
               (scan "accounts"))))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")))
   (lambda () (check-query-policy "tenant" q-or-leak s tparams)))

  ;; 5. Aggregate group-sum missing tenant filter is caught
  (define q-agg-leak
    '(group-sum ("frozen") "balance" "total_balance" (scan "accounts")))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")))
   (lambda () (check-query-policy "tenant" q-agg-leak s tparams)))

  ;; 6. Rule:No-PII-Leak rejects projecting owner_email (even renamed) in public/analytics scope
  (define q-pii-public
    '(project ("id" (as "owner_email" "contact")) (scan "accounts")))
  (for ([sc '("public" "analytics")])
    (check-exn
     (lambda (e)
       (and (exn:diagnostic? e)
            (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "query-sequent")
            (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "no-pii-leak")))
     (lambda () (check-query-policy sc q-pii-public s '()))))

  ;; 7. Non-PII analytics query passes
  (define q-analytics-ok
    '(group-sum ("tenant_id") "balance" "total_balance" (scan "accounts")))
  (check-not-exn (lambda () (check-query-policy "analytics" q-analytics-ok s '())))

  ;; 8. Tenant-scoped query projecting PII with tenant isolation passes
  (define q-tenant-pii
    '(project ("id" "owner_email")
       (filter (= "tenant_id" (param "tenant_id" "int")) (scan "accounts"))))
  (check-not-exn (lambda () (check-query-policy "tenant" q-tenant-pii s tparams))))
