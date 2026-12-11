#lang rosette
(require racket/match
         racket/list
         racket/set
         "sequent.rkt"
         "diagnostics.rkt"
         "vc-scope.rkt"
         "q-schema.rkt"
         "q-core.rkt")

(provide schema-check
         no-pii-leak
         context-isolation
         check-query
         q-rules
         derive-query
         check-query-policy)

(define fixed-scopes '("public" "analytics" "admin"))

;; A query touches one database (G2-27, MD-01; G2-LANGUAGE §4.1): tables declared in two
;; databases do not type. Bindings the schema does not declare (fixpoint/CTE) carry none.
(define (single-database! ast schema)
  (define dbs (remove-duplicates
               (filter-map (lambda (t) (schema-table-db schema t))
                           (sort (set->list (query-referenced-tables ast)) string<?))))
  (when (> (length dbs) 1)
    (parameterize ([current-stage "query-sequent"] [current-rule "single-database"] [current-expr (~s ast)])
      (raise-diagnostic (format "query touches more than one database: ~a" dbs) (hasheq 'databases dbs)))))

(define-rule (schema-check G recur) (list 'schema-check ast schema params) ()
  => (let ([cols (with-diagnostics "query-sequent" "schema-check" (~s ast)
                   (fresh-vc (infer-q-schema ast schema params)))])
       (single-database! ast schema)
       (term 'q-cols cols)))

;; A scope is one of fixed-scopes or a context entry the schema declares with a key tag (G2-27);
;; an untagged entry (an actor) is a parameter, not a scope.
(define (check-scope! scope schema ast)
  (define ctx (and (string? scope) (schema-context schema scope)))
  (unless (or (member scope fixed-scopes) (and ctx (q-context-tag ctx)))
    (parameterize ([current-stage "query-sequent"] [current-rule "scope"] [current-expr (~s ast)])
      (raise-diagnostic (format "unknown query scope: ~s" scope)))))

;; Rule:No-PII-Leak
;; Statically rejects projecting any pii-tagged column in public or analytics scope.
(define-rule (no-pii-leak G recur) (list 'no-pii-leak scope cols ast schema) ()
  => (begin
       (check-scope! scope schema ast)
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

;; Rule:Context-Isolation (G2-27; was Rule:Tenant-Isolation)
;; Semantic non-interference over the scope's declared context key, via Rosette K-relation
;; equivalence across DB_1 / DB_2. Fixed scopes carry none.
(define-rule (context-isolation G recur) (list 'context-isolation scope ast schema params) ()
  => (let ([ctx (and (string? scope) (schema-context schema scope))])
       (when ctx
         (verify-noninterference ast schema params ctx))
       (term 'q-isolation-ok #t)))

(define-rule (check-query G recur) (list 'check-query scope ast schema params)
  ([cols <- G (list 'schema-check ast schema params) 'q-cols]
   [_pii <- G (list 'no-pii-leak scope (term-value cols) ast schema) 'q-pii-ok]
   [_iso <- G (list 'context-isolation scope ast schema params) 'q-isolation-ok])
  => (term 'q-verified (term-value cols)))

(define q-rules (list check-query schema-check no-pii-leak context-isolation))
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
  (check-not-exn (lambda () (check-query-policy "tenant" q-tenant-pii s tparams)))

  ;; 9. G2-27: the key is the declared context, not a literal. A project scope keyed by a
  ;; differently named param and per-table key columns (`pid`, `id`); fg_config tables apart.
  (define ps
    (parse-q-schema
     (hasheq 'context (hasheq 'project (hasheq 'param "req_project" 'type "int" 'tag "project-key")
                              'actor (hasheq 'param "req_user" 'type "int"))
             'tables (list (hasheq 'name "item" 'columns
                                   (list (hasheq 'name "id" 'type "int" 'primary_key #t)
                                         (hasheq 'name "pid" 'type "int" 'tags '("project-key"))
                                         (hasheq 'name "state" 'type "int")))
                           (hasheq 'name "proj" 'columns
                                   (list (hasheq 'name "id" 'type "int" 'tags '("project-key"))))
                           (hasheq 'name "client" 'database "fg_config" 'columns
                                   (list (hasheq 'name "id" 'type "int")))))))
  (define pp '(("req_project" "int")))
  (define (diag-rule thunk)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))]) (thunk) #f))
  (check-not-exn
   (lambda () (check-query-policy "project" '(filter (and (= "pid" (param "req_project" "int")) (= "state" 0))
                                                     (scan "item")) ps pp)))
  (check-not-exn
   (lambda () (check-query-policy "project" '(filter (= "id" (param "req_project" "int")) (scan "proj")) ps pp)))
  (check-equal? (diag-rule (lambda () (check-query-policy "project" '(filter (= "state" 0) (scan "item")) ps pp)))
                "project-isolation")
  ;; the tenant context does not exist in this schema, and an untagged entry is not a scope
  (check-equal? (diag-rule (lambda () (check-query-policy "tenant" '(scan "item") ps '()))) "scope")
  (check-equal? (diag-rule (lambda () (check-query-policy "actor" '(scan "item") ps '(("req_user" "int"))))) "scope")
  (check-equal? (diag-rule (lambda () (check-query-policy "admin"
                                                          '(join (scan "item") (scan "client") (= (col "l" "id") (col "r" "id")))
                                                          ps '())))
                "single-database"))
