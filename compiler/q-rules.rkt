#lang rosette
(require racket/match
         racket/list
         racket/set
         "sequent.rkt"
         "diagnostics.rkt"
         "vc-scope.rkt"
         "q-schema.rkt"
         (only-in "q-interp.rkt" op-sym resolve-single-col resolve-join-col)
         "q-core.rkt")

(provide schema-check
         no-zero-date-literal
         no-int-slash
         no-is-null-on-not-null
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

(define (reject rule ast msg)
  (parameterize ([current-stage "query-sequent"] [current-rule rule] [current-expr (~s ast)])
    (raise-diagnostic msg)))

;; Rule:No-Zero-Date-Literal (G2-20; G2-DESIGN §3.6 1525, §6.2; G2-LANGUAGE §8.1).
;; A literal date with a zero year, month or day (`0000-00-00`, `2024-00-10`, ...)
;; anywhere in a query is rejected: under the S0 sql_mode MySQL refuses to compare
;; with one (ERROR 1525). Q-IR has no date type and no text literal yet, so such a
;; string could only be read as a column reference; this rule names the ban before
;; typing does. The pattern also covers a datetime's date part.
;; TODO(date type, owner of the 1525 row): once Q-IR has a typed date literal, add a
;; QM-27 case where this ban is the ONLY rejection (today schema-check also rejects).
(define (zero-date-literal? x)
  (and (string? x)
       (let ([m (regexp-match #px"^([0-9]{4})-([0-9]{2})-([0-9]{2})(?:[ T].*)?$" x)])
         (and m (or (equal? (cadr m) "0000") (equal? (caddr m) "00") (equal? (cadddr m) "00"))))))

(define-rule (no-zero-date-literal G recur) (list 'no-zero-date-literal ast) ()
  => (begin
       (let walk ([x ast])
         (cond [(pair? x) (walk (car x)) (walk (cdr x))]
               [(zero-date-literal? x)
                (reject "no-zero-date-literal" ast (format "zero-date literal ~s (MySQL 1525 under S0)" x))]))
       (term 'q-zero-date-ok #t)))

;; Rule:No-Int-Slash (G2-21′; G2-DESIGN §2 "Q-IR has no `/` on ints", §6.2; Critic C14, QM-29).
;; Integer `/` means different things per engine (MySQL decimal 7/2 = 3.5000, PG and SQLite
;; truncation), so Q-IR has no `/`: a form headed by `/` anywhere in a query is rejected, before
;; typing would call it an unknown operator. Integer division, when it is added, is its own
;; operator with a defined sign convention.
(define (int-slash-form? x)
  (and (pair? x) (eq? (op-sym (car x)) '/)))

(define-rule (no-int-slash G recur) (list 'no-int-slash ast) ()
  => (begin
       (let walk ([x ast])
         (when (int-slash-form? x)
           (reject "no-int-slash" ast (format "integer `/` in a query: ~s (Q-IR has no `/`)" x)))
         (when (pair? x) (walk (car x)) (walk (cdr x))))
       (term 'q-int-slash-ok #t)))

;; Rule:No-Is-Null-On-Not-Null (G2-20; G2-DESIGN §3.2, Critic C18, amendment A9).
;; is-null / not-null may test only a column whose DERIVED nullability, in the
;; relation the predicate reads, is nullable: a nullable base column, or any column
;; NULL-extended by a left-join (so the anti-join `left-join ... where r.id is-null`
;; is accepted). On a NOT NULL column MySQL's `IS NULL` matches zero dates. The
;; derived columns are q-core's typing (infer-q-schema); an ON predicate sees each
;; side's own columns. not-null is held to the same rule as the DSL kernel's
;; [not-null A] (lang/shen/kernel/terms.shen, KX-1).
(define (null-test-refs p)
  (match p
    [(list (app op-sym (or 'is-null 'not-null)) a) (list a)]
    [(list (app op-sym _) args ...) (append-map null-test-refs args)]
    [_ '()]))

(define-rule (no-is-null-on-not-null G recur) (list 'no-is-null-on-not-null ast schema params) ()
  => (let walk ([node ast] [sch schema])
       (define (column-ref! ref)
         (unless (or (string? ref) (and (pair? ref) (eq? (op-sym (car ref)) 'col)))
           (reject "no-is-null-on-not-null" ast (format "is-null / not-null operand must be a column: ~s" ref))))
       (define (bad ref c)
         (when (q-col-not-null? c)
           (reject "no-is-null-on-not-null" ast
                   (format "is-null / not-null on NOT NULL column ~a (derived nullability)" (q-col-name c)))))
       (match node
         [(list (app op-sym 'filter) pred rel)
          (define cols (infer-q-schema rel sch params))
          (for ([r (null-test-refs pred)])
            (column-ref! r)
            (define-values (_i c) (resolve-single-col r cols))
            (bad r c))
          (walk rel sch)]
         [(list (app op-sym (or 'join 'left-join)) l r on)
          (define lcols (infer-q-schema l sch params))
          (define rcols (infer-q-schema r sch params))
          (for ([x (null-test-refs on)])
            (column-ref! x)
            (define-values (_s _i c) (resolve-join-col x lcols rcols))
            (bad x c))
          (walk l sch)
          (walk r sch)]
         [(list (app op-sym (or 'project 'distinct 'group-sum)) _ ... rel) (walk rel sch)]
         [(list (app op-sym 'union-all) l r) (walk l sch) (walk r sch)]
         [(list (app op-sym 'fixpoint) name base step)
          (walk base sch)
          (walk step (schema-extend sch (q-table name (infer-q-schema base sch params))))]
         [_ (void)])
       (term 'q-null-test-ok #t)))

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
  ([_zd <- G (list 'no-zero-date-literal ast) 'q-zero-date-ok]
   [_is <- G (list 'no-int-slash ast) 'q-int-slash-ok]
   [cols <- G (list 'schema-check ast schema params) 'q-cols]
   [_nn <- G (list 'no-is-null-on-not-null ast schema params) 'q-null-test-ok]
   [_pii <- G (list 'no-pii-leak scope (term-value cols) ast schema) 'q-pii-ok]
   [_iso <- G (list 'context-isolation scope ast schema params) 'q-isolation-ok])
  => (term 'q-verified (term-value cols)))

(define q-rules (list check-query no-zero-date-literal no-int-slash schema-check no-is-null-on-not-null no-pii-leak context-isolation))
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
                "single-database")

  ;; G2-20 static bans over the NULL corpus schema (checks/qnull/schema.json:
  ;; items.owner/score/label nullable; items.id, tags.id NOT NULL). rule-of gives
  ;; the rule of the diagnostic a query raises, or 'pass.
  (define-runtime-path qnull-path "../checks/qnull/schema.json")
  (define ns (load-q-schema qnull-path))
  (define (rule-of scope q)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
      (check-query-policy scope q ns tparams)
      'pass))
  (define ti '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "items")))
  (define tt '(filter (= "tenant_id" (param "tenant_id" "int")) (scan "tags")))
  (define (lj on) `(left-join ,ti ,tt ,on))
  (define on-ok '(= (col "r" "item_id") (col "l" "id")))

  ;; 10. QM-28: the ban reads DERIVED nullability. Pass twin: the anti-join tests
  ;;    tags.id (NOT NULL in its table) after the left-join NULL-extends it.
  (test-case "QM-28 anti-join is-null on a NULL-extended column is accepted"
    (check-equal? (rule-of "tenant" `(project ("id") (filter (is-null "r_id") ,(lj on-ok)))) 'pass)
    (check-equal? (rule-of "tenant" `(project ("id") (filter (not-null "tag") ,(lj on-ok)))) 'pass))
  (test-case "QM-28 is-null on a NOT NULL column is rejected (preserved side, base scan, ON)"
    (check-equal? (rule-of "tenant" `(project ("id") (filter (is-null "id") ,(lj on-ok)))) "no-is-null-on-not-null")
    (check-equal? (rule-of "admin" '(filter (is-null "id") (scan "items"))) "no-is-null-on-not-null")
    (check-equal? (rule-of "admin" '(filter (not-null "tenant_id") (scan "tags"))) "no-is-null-on-not-null")
    (check-equal? (rule-of "tenant" `(project ("id") ,(lj `(and ,on-ok (is-null (col "r" "id")))))) "no-is-null-on-not-null"))
  (test-case "is-null on a non-column operand is a named rejection"
    (check-equal? (rule-of "admin" '(filter (is-null (= "owner" 1)) (scan "items"))) "no-is-null-on-not-null"))
  (test-case "QM-28 is-null on a nullable base column is accepted"
    (check-equal? (rule-of "admin" '(filter (is-null "owner") (scan "items"))) 'pass)
    (check-equal? (rule-of "admin" '(filter (or (not-null "label") (is-null "score")) (scan "items"))) 'pass))

  ;; 10b. A pii tag that a rotating fixpoint step carries into column "a" after 3
  ;;     rounds is seen by no-pii-leak (fixpoint typing iterates to convergence).
  (define rps (parse-q-schema
              (hasheq 'tables (list (hasheq 'name "p" 'columns
                                            (list (hasheq 'name "a" 'type "text") (hasheq 'name "b" 'type "text")
                                                  (hasheq 'name "c" 'type "text") (hasheq 'name "d" 'type "text" 'tags '("pii"))))))))
  (define (rot-pii out)
    `(project (,out) (fixpoint "rec" (project ("a" "b" "c" "d") (scan "p"))
                               (project ("b" "c" "d" "a") (scan "rec")))))
  (test-case "pii rotated into column a by a fixpoint step is rejected by no-pii-leak"
    (check-exn (lambda (e) (and (exn:diagnostic? e) (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "no-pii-leak")))
               (lambda () (check-query-policy "public" (rot-pii "a") rps '()))))

  ;; 11. QM-27: a zero-date literal (zero year, month or day; a datetime too) is
  ;;     rejected by no-zero-date-literal, before typing would call it an unknown
  ;;     column. Twin: a valid date literal is not this rule's (typing rejects it).
  (test-case "QM-27 zero-date literal rejected by no-zero-date-literal"
    (for ([d '("0000-00-00" "2024-00-10" "2024-05-00" "0000-00-00 00:00:00")])
      (check-equal? (rule-of "admin" `(filter (= "label" ,d) (scan "items"))) "no-zero-date-literal" d)))
  (test-case "QM-27 twin: a valid date literal is not a zero date"
    (check-equal? (rule-of "admin" '(filter (= "label" "2024-05-01") (scan "items"))) "schema-check"))

  ;; 12. QM-29: an integer `/` anywhere in a query (a predicate, a nested relation) is rejected
  ;;     by no-int-slash, before typing would call `/` an unknown operator.
  (test-case "QM-29 integer slash rejected by no-int-slash"
    (check-equal? (rule-of "admin" '(filter (= (/ "score" 2) 1) (scan "items"))) "no-int-slash")
    (check-equal? (rule-of "admin" '(project ("id") (filter (> "/" 1) (filter (= ("/" "owner" 3) 0) (scan "items")))))
                  "no-int-slash"))
  (test-case "QM-29 twin: a query with no `/` form is not this rule's"
    (check-equal? (rule-of "admin" '(filter (= "score" 2) (scan "items"))) 'pass)))
