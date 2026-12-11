#lang racket
(require racket/match
         racket/string
         racket/list
         racket/set
         "diagnostics.rkt"
         "q-schema.rkt")

(provide elaborate-datalog
         check-stratification)

(define (sym->str x)
  (cond [(symbol? x) (symbol->string x)]
        [(string? x) x]
        [else (error 'q-datalog "expected identifier, got ~s" x)]))

(define (op-sym x)
  (cond [(symbol? x) x]
        [(string? x) (string->symbol x)]
        [else #f]))

(define (pred->sql-name p)
  (define s (string-replace (sym->str p) "-" "_"))
  (unless (valid-ident? s)
    (error 'q-datalog "invalid predicate identifier: ~s" p))
  s)

(define (param-arg? a)
  (match a
    [(list (app op-sym 'param) _ _) #t]
    [_ #f]))

(define (const-arg? a)
  (or (exact-integer? a) (boolean? a) (param-arg? a)))

(define (var-arg? a)
  (and (not (const-arg? a))
       (or (symbol? a) (string? a))))

(define (var-name a)
  (sym->str a))

(struct dl-atom (pred args negated?) #:transparent)
(struct dl-rule (head body raw) #:transparent)

(define (parse-atom expr [negated? #f])
  (match expr
    [(list (app op-sym 'not) inner)
     (when negated?
       (error 'q-datalog "nested negation is not allowed: ~s" expr))
     (parse-atom inner #t)]
    [(list pred args ...)
     (unless (pair? args)
       (error 'q-datalog "predicate atom must have at least one argument: ~s" expr))
     (dl-atom (pred->sql-name pred) args negated?)]
    [_ (error 'q-datalog "invalid Datalog atom: ~s" expr)]))

(define (parse-rule r)
  (match r
    [(list (app op-sym 'rule) head-expr body-exprs ...)
     (when (null? body-exprs)
       (error 'q-datalog "Datalog rule must have at least one body atom: ~s" r))
     (define head (parse-atom head-expr #f))
     (when (dl-atom-negated? head)
       (error 'q-datalog "rule head cannot be negated: ~s" r))
     (define body (map (lambda (b) (parse-atom b #f)) body-exprs))
     (dl-rule head body r)]
    [_ (error 'q-datalog "invalid Datalog rule: ~s" r)]))

;; Static stratification check using Bellman-Ford over IDB dependency graph.
;; Positive edge P -> Q has weight 0; negative edge P -> not Q has weight 1.
;; Any negative cycle yields stratum growth beyond |IDB| - 1.
(define (check-stratification rules)
  (define idb-preds (remove-duplicates (map (lambda (r) (dl-atom-pred (dl-rule-head r))) rules)))
  (define idb-set (list->set idb-preds))
  (define edges
    (append*
     (for/list ([r rules])
       (define hp (dl-atom-pred (dl-rule-head r)))
       (for/list ([b (dl-rule-body r)]
                  #:when (set-member? idb-set (dl-atom-pred b)))
         (list hp (dl-atom-pred b) (if (dl-atom-negated? b) 1 0))))))
  (define strata (make-hash (for/list ([p idb-preds]) (cons p 0))))
  (define n (length idb-preds))
  (for ([_ (in-range (add1 n))])
    (for ([e edges])
      (match-define (list u v w) e)
      (define cand (+ (hash-ref strata v) w))
      (when (> cand (hash-ref strata u))
        (hash-set! strata u cand))))
  ;; One more pass: any further increase proves a cycle with at least one negative edge.
  (for ([e edges])
    (match-define (list u v w) e)
    (when (> (+ (hash-ref strata v) w) (hash-ref strata u))
      (parameterize ([current-stage "datalog"]
                     [current-rule "stratification"]
                     [current-expr (~s (list u v))])
        (raise-diagnostic
         (format "unstratified cyclic negation involving predicates ~a and ~a" u v)
         (hasheq 'predicates (list u v))))))
  ;; Reject mutual positive recursion across distinct IDB predicates in the same stratum.
  (define (reachable-from start)
    (let loop ([frontier (list start)] [seen (set)])
      (if (null? frontier)
          seen
          (let* ([cur (car frontier)]
                 [nbrs (for/list ([e edges] #:when (and (equal? (first e) cur)
                                                        (= (third e) 0)))
                         (second e))]
                 [fresh (filter (lambda (x) (not (set-member? seen x))) nbrs)])
            (loop (append (cdr frontier) fresh)
                  (for/fold ([s seen]) ([x fresh]) (set-add s x)))))))
  (for ([p idb-preds])
    (define reach (reachable-from p))
    (for ([q (in-set reach)] #:unless (equal? p q))
      (when (set-member? (reachable-from q) p)
        (parameterize ([current-stage "datalog"]
                       [current-rule "stratification"]
                       [current-expr (~s (list p q))])
          (raise-diagnostic
           (format "mutual recursion between ~a and ~a is not supported by single-CTE fixpoint" p q))))))
  (for/hash ([(k v) (in-hash strata)]) (values k v)))

(define (validate-rules! rules schema)
  (define edb-map (q-schema-table-map schema))
  (define arities (make-hash))
  (for ([(tname tbl) (in-hash edb-map)])
    (hash-set! arities tname (length (q-table-cols tbl))))
  (for ([r rules])
    (define hp (dl-atom-pred (dl-rule-head r)))
    (when (hash-has-key? edb-map hp)
      (parameterize ([current-stage "datalog"] [current-rule "schema"] [current-expr (~s (dl-rule-raw r))])
        (raise-diagnostic (format "cannot define Datalog rule for base table ~a" hp))))
    (define ha (length (dl-atom-args (dl-rule-head r))))
    (if (hash-has-key? arities hp)
        (unless (= (hash-ref arities hp) ha)
          (parameterize ([current-stage "datalog"] [current-rule "arity"] [current-expr (~s (dl-rule-raw r))])
            (raise-diagnostic (format "arity mismatch for predicate ~a" hp))))
        (hash-set! arities hp ha)))
  ;; Validate body atoms, arities, and range-restriction safety
  (for ([r rules])
    (define pos-vars (mutable-set))
    (for ([b (dl-rule-body r)])
      (define bp (dl-atom-pred b))
      (unless (hash-has-key? arities bp)
        (parameterize ([current-stage "datalog"] [current-rule "schema"] [current-expr (~s (dl-rule-raw r))])
          (raise-diagnostic (format "unknown predicate ~a" bp))))
      (unless (= (hash-ref arities bp) (length (dl-atom-args b)))
        (parameterize ([current-stage "datalog"] [current-rule "arity"] [current-expr (~s (dl-rule-raw r))])
          (raise-diagnostic (format "arity mismatch in body atom ~a" bp))))
      (unless (dl-atom-negated? b)
        (for ([a (dl-atom-args b)] #:when (var-arg? a))
          (set-add! pos-vars (var-name a)))))
    ;; Safety: every head variable and every negated-atom variable must be bound positively
    (for ([a (dl-atom-args (dl-rule-head r))] #:when (var-arg? a))
      (unless (set-member? pos-vars (var-name a))
        (parameterize ([current-stage "datalog"] [current-rule "safety"] [current-expr (~s (dl-rule-raw r))])
          (raise-diagnostic (format "unsafe rule: head variable ~a is not bound in a positive body atom" (var-name a))))))
    (for ([b (dl-rule-body r)] #:when (dl-atom-negated? b))
      (for ([a (dl-atom-args b)] #:when (var-arg? a))
        (unless (set-member? pos-vars (var-name a))
          (parameterize ([current-stage "datalog"] [current-rule "safety"] [current-expr (~s (dl-rule-raw r))])
            (raise-diagnostic (format "unsafe rule: negated variable ~a is not bound in a positive body atom" (var-name a)))))))))

(define (join-fresh-right-name base used)
  (if (not (set-member? used base))
      base
      (let loop ([k 1])
        (define cand (if (= k 1) (format "r_~a" base) (format "r~a_~a" k base)))
        (if (set-member? used cand) (loop (add1 k)) cand))))

(define (and-preds preds)
  (cond [(null? preds) #t]
        [(null? (cdr preds)) (car preds)]
        [else (foldl (lambda (p acc) (list "and" acc p)) (car preds) (cdr preds))]))

(define (disambiguate-col-names names)
  (define-values (rev _)
    (for/fold ([acc '()] [used (set)]) ([nm names])
      (define clean (if (valid-ident? nm) nm "col"))
      (define chosen
        (if (not (set-member? used clean))
            clean
            (let loop ([k 1])
              (define cand (format "~a_~a" clean k))
              (if (set-member? used cand) (loop (add1 k)) cand))))
      (values (cons chosen acc) (set-add used chosen))))
  (reverse rev))

(define (elaborate-atom atom rel-ast rel-cols)
  (define vmap (make-hash))
  (define filters '())
  (for ([arg (dl-atom-args atom)] [col rel-cols])
    (cond
      [(var-arg? arg)
       (define vn (var-name arg))
       (if (hash-has-key? vmap vn)
           (set! filters (cons (list "=" (hash-ref vmap vn) col) filters))
           (hash-set! vmap vn col))]
      [(const-arg? arg)
       (set! filters (cons (list "=" col arg) filters))]
      [else (error 'q-datalog "invalid argument in atom: ~s" arg)]))
  (define ast (if (null? filters) rel-ast (list "filter" (and-preds (reverse filters)) rel-ast)))
  (values ast rel-cols (for/hash ([(k v) (in-hash vmap)]) (values k v))))

(define (elaborate-body body rel-lookup)
  (for ([b body] #:when (dl-atom-negated? b))
    (parameterize ([current-stage "datalog"] [current-rule "negation"] [current-expr (~s b)])
      (raise-diagnostic "stratified negation is not supported in positive q-core elaboration")))
  (define-values (first-ast first-cols first-vmap)
    (let* ([a (car body)]
           [info (rel-lookup (dl-atom-pred a))])
      (elaborate-atom a (car info) (cdr info))))
  (for/fold ([acc-ast first-ast] [acc-cols first-cols] [acc-vmap first-vmap])
            ([a (cdr body)])
    (define info (rel-lookup (dl-atom-pred a)))
    (define-values (r-ast r-cols r-vmap) (elaborate-atom a (car info) (cdr info)))
    (define shared-vars
      (for/list ([v (sort (hash-keys r-vmap) string<?)]
                 #:when (hash-has-key? acc-vmap v))
        v))
    (define on-preds
      (for/list ([v shared-vars])
        (list "=" (list "col" "l" (hash-ref acc-vmap v))
                  (list "col" "r" (hash-ref r-vmap v)))))
    (define on-pred (and-preds on-preds))
    (define init-used (list->set acc-cols))
    (define-values (rev-r-out r-rename _)
      (for/fold ([outs '()] [rmap (hash)] [used init-used]) ([rc r-cols])
        (define out-name (join-fresh-right-name rc used))
        (values (cons out-name outs) (hash-set rmap rc out-name) (set-add used out-name))))
    (define next-cols (append acc-cols (reverse rev-r-out)))
    (define next-vmap
      (for/fold ([m acc-vmap]) ([(v rc) (in-hash r-vmap)])
        (if (hash-has-key? m v) m (hash-set m v (hash-ref r-rename rc)))))
    (values (list "join" acc-ast r-ast on-pred) next-cols next-vmap)))

(define (project-head head body-ast body-vmap target-cols)
  (define items
    (for/list ([arg (dl-atom-args head)] [dst target-cols])
      (unless (var-arg? arg)
        (error 'q-datalog "rule head arguments must be variables: ~s" head))
      (define src (hash-ref body-vmap (var-name arg)))
      (if (equal? src dst) src (list "as" src dst))))
  (list "project" items body-ast))

(define (union-all-list asts)
  (if (null? (cdr asts))
      (car asts)
      (foldl (lambda (r acc) (list "union-all" acc r)) (car asts) (cdr asts))))

(define (toposort-idbs rules)
  (define idbs (remove-duplicates (map (lambda (r) (dl-atom-pred (dl-rule-head r))) rules)))
  (define idb-set (list->set idbs))
  (define deps
    (for/hash ([p idbs])
      (define ds
        (for*/set ([r rules]
                   #:when (equal? (dl-atom-pred (dl-rule-head r)) p)
                   [b (dl-rule-body r)]
                   [bp (in-value (dl-atom-pred b))]
                   #:when (and (set-member? idb-set bp) (not (equal? bp p))))
          bp))
      (values p ds)))
  (define visited (mutable-set))
  (define order '())
  (define (visit p)
    (unless (set-member? visited p)
      (set-add! visited p)
      (for ([d (sort (set->list (hash-ref deps p)) string<?)])
        (visit d))
      (set! order (cons p order))))
  (for ([p idbs]) (visit p))
  (reverse order))

(define (elaborate-datalog raw-rules raw-goal schema [project-cols #f])
  (define rules (map parse-rule raw-rules))
  (validate-rules! rules schema)
  (void (check-stratification rules))
  (define goal (parse-atom raw-goal #f))
  (when (dl-atom-negated? goal)
    (error 'q-datalog "goal predicate cannot be negated"))

  ;; Map of relation name -> (cons ast col-names)
  (define rel-env (make-hash))
  (for ([(tname tbl) (in-hash (q-schema-table-map schema))])
    (hash-set! rel-env tname (cons (list "scan" tname) (map q-col-name (q-table-cols tbl)))))

  (define order (toposort-idbs rules))
  (for ([p order])
    (define p-rules (filter (lambda (r) (equal? (dl-atom-pred (dl-rule-head r)) p)) rules))
    (define-values (rec-rules base-rules)
      (partition (lambda (r)
                   (ormap (lambda (b) (equal? (dl-atom-pred b) p)) (dl-rule-body r)))
                 p-rules))
    (when (null? base-rules)
      (parameterize ([current-stage "datalog"] [current-rule "base-case"] [current-expr (~s p)])
        (raise-diagnostic (format "recursive predicate ~a has no non-recursive base rule" p))))
    ;; Infer canonical column names from first base rule
    (define first-base (car base-rules))
    (define-values (_b-ast _b-cols first-vmap)
      (elaborate-body (dl-rule-body first-base) (lambda (nm) (hash-ref rel-env nm))))
    (define inferred-cols
      (disambiguate-col-names
       (for/list ([arg (dl-atom-args (dl-rule-head first-base))])
         (define vn (var-name arg))
         (hash-ref first-vmap vn vn))))
    (define base-asts
      (for/list ([br base-rules])
        (define-values (bast _bcols bvmap)
          (elaborate-body (dl-rule-body br) (lambda (nm) (hash-ref rel-env nm))))
        (if (and (= (length (dl-rule-body br)) 1)
                 (equal? (for/list ([a (dl-atom-args (dl-rule-head br))]) (hash-ref bvmap (var-name a)))
                         inferred-cols)
                 (equal? _bcols inferred-cols))
            bast
            (project-head (dl-rule-head br) bast bvmap inferred-cols))))
    (define base-union (union-all-list base-asts))
    (define p-ast
      (if (null? rec-rules)
          base-union
          (let* ([rec-lookup (lambda (nm)
                               (if (equal? nm p)
                                   (cons (list "scan" p) inferred-cols)
                                   (hash-ref rel-env nm)))]
                 [rec-asts
                  (for/list ([rr rec-rules])
                    (define-values (rast _rcols rvmap)
                      (elaborate-body (dl-rule-body rr) rec-lookup))
                    (project-head (dl-rule-head rr) rast rvmap inferred-cols))])
            (list "fixpoint" p base-union (union-all-list rec-asts)))))
    (hash-set! rel-env p (cons p-ast inferred-cols)))

  (define gp (dl-atom-pred goal))
  (unless (hash-has-key? rel-env gp)
    (error 'q-datalog "unknown goal predicate: ~a" gp))
  (define ginfo (hash-ref rel-env gp))
  (define gcols (cdr ginfo))
  (unless (= (length gcols) (length (dl-atom-args goal)))
    (error 'q-datalog "goal arity mismatch for ~a" gp))
  (define-values (filtered-ast _cols _vmap)
    (elaborate-atom goal (car ginfo) gcols))
  (define projected-ast
    (if project-cols
        (list "project" project-cols filtered-ast)
        filtered-ast))
  (list "distinct" projected-ast))

;; ---------------------------------------------------------------------------
;; Unit Tests
;; ---------------------------------------------------------------------------

(module+ test
  (require rackunit racket/runtime-path "q-core.rkt" "q-render.rkt" "q-rules.rkt" (only-in "q-dom.rkt" run-q-conc))
  (define-runtime-path schema-path "../specs/q-schema.json")
  (define s (load-q-schema schema-path))
  (define rbac-rules
    '((rule (reachable-org t u o) (org-members t u o))
      (rule (reachable-org t u child) (reachable-org t u parent) (org-edges t parent child))
      (rule (can-view-account t u a) (reachable-org t u o) (org-accounts t o a))))
  (define goal
    '(can-view-account (param "tenant_id" "int") (param "user_id" "int") a))
  (define ast (elaborate-datalog rbac-rules goal s))
  (define params '(("tenant_id" "int") ("user_id" "int")))

  ;; 1. Elaborated Datalog RBAC query passes Rule:Tenant-Isolation and schema checks!
  (check-not-exn (lambda () (check-query-policy "tenant" ast s params)))

  ;; 2. SQL renders cleanly with WITH RECURSIVE for both PG and SQLite
  (define pg-sql (render-sql-query ast s params 'pg))
  (define sq-sql (render-sql-query ast s params 'sqlite))
  (check-regexp-match #rx"WITH RECURSIVE reachable_org" pg-sql)
  (check-regexp-match #rx"\\$1" pg-sql)
  (check-regexp-match #rx"\\$2" pg-sql)
  (check-regexp-match #rx"WITH RECURSIVE reachable_org" sq-sql)
  (check-regexp-match #rx"\\?1" sq-sql)
  (check-regexp-match #rx"\\?2" sq-sql)

  ;; 3. Concrete evaluation computes transitive closure including cycles without hanging
  (define db
    (hash "org_members" '((10 100 1) (20 100 1))
          "org_edges" '((10 1 2) (10 2 3) (10 3 1) (20 1 9))
          "org_accounts" '((10 1 101) (10 3 103) (20 9 999))))
  (define res (run-q-conc ast db s (hash "tenant_id" 10 "user_id" 100)))
  (check-equal? (list->set res) (set '(10 100 101) '(10 100 103)))

  ;; 4. Broken RBAC rule (forgetting to match tenant_id on org_edges) is caught by Rule:Tenant-Isolation!
  (define leaky-rbac-rules
    '((rule (reachable-org t u o) (org-members t u o))
      (rule (reachable-org t u child) (reachable-org t u parent) (org-edges t2 parent child))
      (rule (can-view-account t u a) (reachable-org t u o) (org-accounts t o a))))
  (define leaky-ast (elaborate-datalog leaky-rbac-rules goal s))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "tenant-isolation")))
   (lambda () (check-query-policy "tenant" leaky-ast s params)))

  ;; 5. Unstratified cyclic negation is rejected statically (1-cycle and 2-cycle)
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "datalog")
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "stratification")))
   (lambda ()
     (elaborate-datalog
      '((rule (bad t u o) (org-members t u o) (not (bad t u o))))
      '(bad (param "tenant_id" "int") (param "user_id" "int") o)
      s)))
  (check-exn
   (lambda (e)
     (and (exn:diagnostic? e)
          (equal? (hash-ref (exn:diagnostic-payload e) 'rule) "stratification")))
   (lambda ()
     (elaborate-datalog
      '((rule (p t u o) (org-members t u o) (not (q t u o)))
        (rule (q t u o) (org-members t u o) (not (p t u o))))
      '(p (param "tenant_id" "int") (param "user_id" "int") o)
      s))))
