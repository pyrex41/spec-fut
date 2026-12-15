#lang racket/base
;; op-elab: the op elaborator (G2-34; G2-DAG row G2-34 [CRITIC-PATCH C4], G2-DAG-PG row G2-34 KEEP;
;; G2-DESIGN §2.8, §3.6, §5.2; DSL-KERNEL K9 "Op-level checks"). tcb-report class: support. It
;; interprets nothing: the perform loop is G4 and the effect fakes are G2E. It turns an op's ordered
;; statement list (dsl-read S-IR, G2S-DAG G2-34 row) into the op machine and judges it statically.
;;
;; The machine. state = {pc, locals}, selector = pc, input = {req, resp: Resp}, output = {request:
;; Req}, Req = Query | Dml | Port | Lock | Begin | Commit | Rollback | Savepoint | Release |
;; RollbackTo | Abort | Respond. A `req` node is one suspension (one K-IR step): it issues its Req,
;; and its edges name the next pc per Resp case (a read: row / none; a DML: ok / sql-err; a lock:
;; 1 / 0 / none; a port: ok / failure; env outcomes: (env E)). A `branch` node is a decision inside a
;; step (a guard over locals and input words). Each req node carries its transaction tokens, the
;; effects column of its row: protocol-rules' alphabet (sql-begin/commit/rollback, savepoints,
;; (emit port op phase)) plus two op-level tokens judged here and stripped before protocol-rules:
;; (sql-snapshot) and (lock name).
;;
;; The pipeline (authenticate, permission, rate-limit, scope, audit) is the pipeline actors' (G1,
;; G2E): each fallible step is a branch on an input word with its declared error. (dry-run ...
;; [(outer-tx)]) splits the machine on the input word `dry` (G2-DESIGN §5.2.4); on dry = 1:
;;  - with (outer-tx), an outer transaction `dry` opens at that step and rolls back at the end;
;;  - no commit is outermost (G2-DESIGN §5.2 item 5; the G2-29 advisory): with (outer-tx) an op tx
;;    is a savepoint in `dry` (DSL-KERNEL K9), whose close is a nested sql-commit (a release) while
;;    `dry` rolls back; with no outer tx, the op tx's commit is rewritten to sql-rollback;
;;  - an emit on a `dry_run suppress` port is dropped (no request, no token; EM-05's use site).
;;
;; Judgments (each fails closed with a diagnostic, stage "op-elab"):
;;  - scope: every name an expression reads is bound (an op input, let, let-port, read-one,
;;    decode-vocab, lock, a DML binder, a swallow default). The (on (sql-err s)) binder is bound
;;    only as a `(cause s)` fail argument: any other read of it (a guard, a let, a respond, a DML
;;    value) is rejected under err-cooccur (QM-19), so the arm is ONE handler (DSL-KERNEL K8) that
;;    cannot give co-occurring classes different responses. Names bound
;;    in a tx body, a seq (a template expansion) or a collect-errors check flow on; names bound in
;;    when/unless/if, an `or` arm or a swallow body do not (SW-2). Full typing is the Shen kernel's.
;;  - error cases: every `fail` names a declared http-error; every on-env a declared env-outcome
;;    whose map is a declared http-error; the sql-errors responses are declared; every path ends in
;;    exactly one respond/fail/abort ("respond"); A6: an (on (sql-err s)) arm ends in fail/abort or
;;    starts with rollback-to.
;;  - port calls: the port and op are declared. let-port reads a readable kind at a phase the port
;;    declares (pre_tx outside op transactions, in_tx inside one; the dry-run outer transaction
;;    stands where the body starts, terms.shen); EM-03 at the use site (kind rule 7, C10): ANY
;;    let-port on an append/enqueue/http_out port is rejected, whether or not its result reaches a
;;    guard or the response (stricter than kind rule 7, fail closed: requests are `emit`
;;    statements, whose results are never bound); consume_decide is an ordered Port
;;    Req/Resp (A3). An `emit` names a request kind (append/enqueue/http_out).
;;  - the emit-token <-> request-slot link (G2-29 advisory, protocol-rules.rkt:80): in every row an
;;    emit token appears iff the row's Req is that port op's request, exactly once ("slot-link").
;;  - the phase judgment: protocol-rules' check-protocol on every path's token program, with the
;;    signature's ports (EM-01, EM-07, EM-LP1; post_commit dropped on rollback).
;;  - sql-snapshot (Critic C4; QM-48): the read view is taken at the first read inside a
;;    transaction (a read-one, decode-vocab or read-page while a transaction is open), where the
;;    token (sql-snapshot) is placed; a `lock` after it in the same outermost transaction is
;;    rejected unless (legacy-snapshot OP dry-run (why ...)) declares it, and then only on dry = 1
;;    paths. A lock outside every transaction is rejected (A2).
;;  - err-cooccur (QM-19): q-rules' err-cooccur on each DML statement's reachable class set (from
;;    the columns it writes, over-approximated: dup-key and fk-missing always; bad-param always when
;;    the module's session declares (prepares emulated) (G2S-LANGUAGE E4); not-null, too-long,
;;    out-of-range, bad-date and bad-string from the column facts) and its class -> response map
;;    (the on-arm, whose binder is cause-only, or a covering swallow: one response; else the
;;    module's sql-errors forms).
;; Quantification: the flags are the let-port results of control_read ops whose `out` is bool.
;; Every valuation of them and of `dry` is explored, each over every path: a guard the valuation
;; decides takes its branch; any other guard (data, pipeline inputs) takes both; a lock's result is
;; tracked (1, 0, none) so (some-is got 1) is decided. Paths are explored as states (pc, tokens,
;; snapshot, lock facts), deduplicated; the machine is a DAG, so this terminates.
;; Boundaries (not elaborated here): deviations and invariants (G2S-07/G2S-08), env outcomes caught
;; by a (catches throwable) swallow (tx-lost continuations, G2S-07/G2E), statements `case` and
;; read-page bodies beyond the read, range obligations (G2-DESIGN §2.8; not in the row's acceptance).
;;
;;   racket compiler/lang/op-elab.rkt FILE.g2s.shen   -> "OP <name> pcs=N valuations=V states=S
;;                                                        programs=P responses=(...)" per op, then
;;                                                        "PASS op-elab: FILE"; exit 1 on a rejection
(require racket/match racket/list racket/string
         "dsl-read.rkt" "../effect-sig.rkt" "../protocol-rules.rkt" "../diagnostics.rkt"
         (only-in "../q-rules.rkt" err-cooccur))
(provide (struct-out node) (struct-out machine) collect-decls op-elab op-check op-check-forms
         check-slot-link flag-names)

(define (reject rule fmt . xs)
  (parameterize ([current-stage "op-elab"] [current-rule rule]) (raise-diagnostic (apply format fmt xs))))

;; ---------------------------------------------------------------- declarations
(struct decls (errors sql-map envs ports locks queries tables types snapshots emulated?) #:transparent)
(define (u x) (string-replace (symbol->string x) "-" "_"))
(define (clauses cs) (for/hasheq ([c cs] #:when (and (pair? c) (symbol? (car c)))) (values (car c) (cdr c))))

(define (collect-decls forms)
  (define errors (make-hasheq)) (define envs (make-hasheq)) (define queries (make-hasheq))
  (define tables (make-hasheq)) (define types (make-hasheq)) (define locks (make-hasheq))
  (define sql-map '()) (define snapshots '()) (define emulated? #f)
  (for ([f forms])
    (match f
      [(list 'http-error (? symbol? n) cs ...)
       (match (hash-ref (clauses cs) 'status #f)
         [(list (? exact-integer? s)) (hash-set! errors n s)]
         [_ (reject "error-case" "http-error ~a: no (status N)" n)])]
      [(list 'sql-errors (? symbol? e) (list (? symbol? cls) ...))
       (for ([c cls])
         (when (assq c sql-map) (reject "error-case" "sql-errors: class ~a mapped twice" c))
         (set! sql-map (cons (cons c e) sql-map)))]
      [(list 'env-outcome (? symbol? n) cs ...)
       (define h (clauses cs))
       (hash-set! envs n (list (hash-ref h 'post-state #f) (match (hash-ref h 'map #f) [(list (? symbol? e)) e] [_ #f])))]
      [(list 'lock-decl (? symbol? n) _ ...) (hash-set! locks n #t)]
      [(list 'query (? symbol? n) cs ...)
       (hash-set! queries n (match (hash-ref (clauses cs) 'params '()) [(list ps ...) (length ps)]))]
      [(list 'table (? symbol? n) cs ...)
       (hash-set! tables n (match (hash-ref (clauses cs) 'columns '())
                             [(list (list (? symbol? c) ty null) ...) (map list c ty null)]
                             [x (reject "dml" "table ~a: bad columns ~s" n x)]))]
      [(list 'type (? symbol? n) d) (hash-set! types n d)]
      ;; E4: under emulated prepares a bound parameter can fail as the 1525 class bad-param
      [(list 'session (? symbol?) cs ...)
       (when (equal? (hash-ref (clauses cs) 'prepares #f) '(emulated)) (set! emulated? #t))]
      [(list 'legacy-snapshot (? symbol? op) (? symbol? branch) _ ...)
       (unless (eq? branch 'dry-run) (reject "sql-snapshot" "legacy-snapshot ~a: unsupported branch ~a (dry-run only)" op branch))
       (set! snapshots (cons (cons op branch) snapshots))]
      [_ (void)]))
  (for ([ce sql-map])
    (unless (hash-ref errors (cdr ce) #f) (reject "error-case" "sql-errors maps ~a to undeclared error ~a" (car ce) (cdr ce))))
  (for ([(n v) envs])
    (unless (and (cadr v) (hash-ref errors (cadr v) #f))
      ;; an env outcome whose map is another env outcome (a tx-lost chain) is G2S-07's
      (unless (and (cadr v) (hash-ref envs (cadr v) #f))
        (reject "error-case" "env-outcome ~a maps to no declared error" n))))
  ;; the port records are G2-29's (effect-sig check-port-records: fields, kinds, EM-02/06/08/09/10)
  (define records (hash-ref (sir->ports forms) 'ports))
  (check-port-records records)
  (define ports (for/hash ([p records]) (values (hash-ref p 'name) p)))
  (decls errors (reverse sql-map) envs ports locks queries tables types snapshots emulated?))

(define (port-of d p) (or (hash-ref (decls-ports d) (u p) #f) (reject "port-call" "no such port ~a" p)))
(define (port-op d p o)
  (or (findf (lambda (h) (equal? (hash-ref h 'op) (u o))) (hash-ref (port-of d p) 'ops))
      (reject "port-call" "port ~a has no op ~a" p o)))
(define (kind d p) (hash-ref (port-of d p) 'kind))
(define (phases d p) (hash-ref (port-of d p) 'phase '()))

;; ---------------------------------------------------------------- the machine
;; kind: 'req (a suspension), 'branch (a guard), 'split (the dry input word), 'stop (a path that
;; ends with no response; reaching one is rejected with `why`)
(struct node (pc kind req tokens edges stack) #:transparent)
(struct machine (op entry nodes flags) #:transparent)

(struct ctx (stack optx dry envs swallow check-err) #:transparent)
;; stack: open transactions, innermost first ("dry" is the dry-run outer one); optx: op tx depth;
;; envs: on-env outcomes of the enclosing op transactions; swallow: #f or (catches . pc);
;; check-err: #f or the pc a `fail` inside a collect-errors check jumps to (and its error box)

(define (op-elab d op)
  (match-define (list* 'op (? symbol? name) cs) op)
  (define h (clauses cs))
  (define nodes (make-hasheq))
  (define n 0)
  (define (new! kind req tokens edges stack)
    (set! n (add1 n))
    (hash-set! nodes n (node n kind req tokens edges stack))
    n)
  (define txn 0)
  (define flags '())
  (define (stop why stack) (new! 'stop why '() '() stack))
  (define (rollbacks stack) (for/list ([t stack]) (list 'sql-rollback t)))
  ;; a response closes every open transaction: a fail or an abort rolls the op transactions back,
  ;; and the dry-run outer transaction always rolls back
  (define (respond resp c)
    (new! 'req (list 'Respond resp) (rollbacks (ctx-stack c)) '() (ctx-stack c)))
  (define (error-node e c)
    (unless (hash-ref (decls-errors d) e #f) (reject "error-case" "~a: fail names undeclared error ~a" name e))
    (respond (list 'error e) c))
  (define inputs
    (match (hash-ref h 'input '())
      [(list (list (? symbol? x) _ ...) ...) x]))
  ;; ---- expressions: scope only
  ;; env: innermost first; a symbol is an ordinary binder, (sql-err s) an on-arm binder (cause-only)
  (define (head-of x) (string->symbol (car (string-split (symbol->string x) "." #:trim? #f))))
  (define (binding env x)
    (define h (head-of x))
    (cond [(memq x '(true false unit)) 'plain]
          [(findf (lambda (b) (or (eq? b h) (equal? b (list 'sql-err h)))) env)
           => (lambda (b) (if (pair? b) 'sql-err 'plain))]
          [else #f]))
  (define (bound? env x) (eq? (binding env x) 'plain))
  (define (expr! env e [cols '()])
    (match e
      [(? symbol? x)
       (when (eq? (binding env x) 'sql-err)
         (reject "err-cooccur" "~a: the (on (sql-err ~a)) binder is read outside a (cause ~a) fail argument: the arm may not distinguish SQL error classes (QM-19, DSL-KERNEL K8 one handler)" name x x))
       (unless (or (bound? env x) (memq x cols)) (reject "scope" "~a: unbound name ~a" name x))]
      [(list (or 'text 'enum 'col) _ ...) (void)]
      [(list 'ctor _ args ...) (for ([a args]) (expr! env a cols))]
      [(list 'record (list _ vs) ...) (for ([v vs]) (expr! env v cols))]
      [(list 'arg x) (expr! env x)]
      [(list (? symbol?) args ...) (for ([a args]) (expr! env a cols))]
      [_ (void)]))
  ;; ---- binders that flow on (tx bodies, seq, collect-errors checks; not when/unless/if, or-arms)
  (define (binders s)
    (match s
      [(list (or 'let 'let-port 'read-one 'read-page 'decode-vocab 'lock 'insert 'update-present 'update-dirty
                 'soft-delete 'delete) (? symbol? x) _ ...) (list x)]
      [(list 'tx _ ...) (append-map binders (tx-body s))]
      [(list 'seq ss ...) (append-map binders ss)]
      [(list 'collect-errors v cs ...)
       (cons v (append* (for/list ([c cs]) (match c [(list 'check _ ss ...) (append-map binders ss)]
                                                   [(list 'then ss ...) (append-map binders ss)] [_ '()]))))]
      [(list 'swallow cs ...) (for/list ([c cs] #:when (and (pair? c) (eq? (car c) 'default))) (cadr c))]
      [_ '()]))
  (define (tx-body s) (filter (lambda (x) (not (and (pair? x) (eq? (car x) 'on-env)))) (cdr s)))
  ;; ---- statements: (el ss env c k) -> the entry pc of ss, continuing at k
  (define (el ss env c k)
    (if (null? ss) k
        (let ([rest (el (cdr ss) (append (binders (car ss)) env) c k)])
          (stmt (car ss) env c rest))))
  (define (in-tx? c) (pair? (ctx-stack c)))
  (define (env-edges c)
    (if (and (in-tx? c) (not (and (ctx-swallow c) (eq? (car (ctx-swallow c)) 'throwable))))
        (for/list ([e (ctx-envs c)])
          (define m (cadr (hash-ref (decls-envs d) e)))
          (cons (list 'env e) (respond (list 'error m) c)))
        '()))
  (define (fail-target e c)
    (match (ctx-check-err c)
      [#f (error-node e c)]
      [(cons pc box) (unless (hash-ref (decls-errors d) e #f) (reject "error-case" "~a: fail names undeclared error ~a" name e))
                     (set-box! box (cons e (unbox box))) pc]))
  (define (or-arm arm env c k)
    (match arm
      [#f k]
      [(list 'or ss ...) (el ss env c (stop "an `or` arm falls through (it must end in fail, abort or respond)" (ctx-stack c)))]))
  (define (opt-or xs) (findf (lambda (x) (and (pair? x) (eq? (car x) 'or))) xs))
  (define (read-node q args env c k arm x)
    (unless (hash-ref (decls-queries d) q #f) (reject "query" "~a: no such query ~a" name q))
    (unless (= (length args) (hash-ref (decls-queries d) q)) (reject "query" "~a: query ~a takes ~a params, given ~a" name q (hash-ref (decls-queries d) q) (length args)))
    (for ([a args]) (expr! env a))
    (new! 'req (list 'Query q x) '() (append (list (cons 'row k) (cons 'none (or-arm arm env c k))) (env-edges c)) (ctx-stack c)))
  (define (classes-of tb cols)
    (define tcols (or (hash-ref (decls-tables d) tb #f) (reject "dml" "~a: no such table ~a" name tb)))
    (define (base ty [seen '()])
      (match ty
        [(? symbol? t) (if (memq t seen) ty (let ([def (hash-ref (decls-types d) t #f)]) (if def (base def (cons t seen)) ty)))]
        [(list 'newtype t) (base t seen)]
        [_ ty]))
    (remove-duplicates
     (append '(dup-key fk-missing)
             (if (decls-emulated? d) '(bad-param) '())
             (append* (for/list ([c cols])
                        (define col (or (assq c tcols) (reject "dml" "~a: table ~a has no column ~a" name tb c)))
                        (append (if (eq? (caddr col) 'not-null) '(not-null) '())
                                (match (base (cadr col))
                                  [(list 'text _ ... ) (append '(too-long) (if (memq 'utf8mb3 (base (cadr col))) '(bad-string) '()))]
                                  [(list 'int _ ...) '(out-of-range)]
                                  [(list (or 'date 'datetime 'timestamp) _ ...) '(bad-date)]
                                  [_ '()])))))))
  (define (dml s env c k)
    (match-define (list* kd (? symbol? x) (? symbol? tb) cls) s)
    (unless (in-tx? c) (reject "dml" "~a: ~a ~a outside a transaction" name kd x))
    (define on (findf (lambda (y) (and (pair? y) (eq? (car y) 'on))) cls))
    (define cols-of (map car (hash-ref (decls-tables d) tb (lambda () (reject "dml" "~a: no such table ~a" name tb)))))
    (define written
      (append*
       (for/list ([y cls])
         (match y
           [(list 'values (list (? symbol? col) e) ...) (for ([v e]) (expr! env v)) col]
           [(list (or 'assign 'touch) (list (? symbol? col) e) ...) (for ([v e]) (expr! env v cols-of)) col]
           [(list 'where p) (expr! env p cols-of) '()]
           [(list 'on _ ...) '()]
           [_ (reject "dml" "~a: ~a ~a: bad clause ~s" name kd x y)]))))
    (define classes (classes-of tb written))
    (define mapping
      (cond [on (for/list ([cl classes]) (cons cl 'on-arm))]
            [(ctx-swallow c) (for/list ([cl classes]) (cons cl 'swallowed))]
            [else (decls-sql-map d)]))
    (with-handlers ([exn:diagnostic? (lambda (e) (reject "err-cooccur" "~a: ~a" name (hash-ref (exn:diagnostic-payload e) 'reason)))])
      (err-cooccur (list kd x tb) classes mapping))
    (define err-pc
      (cond
        [on (match (err-phase name on)
              [(list 'on (list 'sql-err (? symbol? sv)) arm ...)
               (define cont (if (and (pair? arm) (pair? (car arm)) (eq? (caar arm) 'rollback-to)) k
                                (stop "A6: an (on (sql-err s)) arm that continues must start with rollback-to" (ctx-stack c))))
               (el arm (cons (list 'sql-err sv) env) c cont)]
              [_ (reject "dml" "~a: bad on clause ~s" name on)])]
        [(ctx-swallow c) (cdr (ctx-swallow c))]
        [else (fail-target (cdr (assq (car classes) (decls-sql-map d))) c)]))
    (new! 'req (list 'Dml kd tb x) '() (append (list (cons 'ok k) (cons 'sql-err err-pc)) (env-edges c)) (ctx-stack c)))
  (define (stmt s env c k)
    (match s
      [(list 'let (? symbol? x) e) (expr! env e) k]
      [(list 'seq ss ...) (el ss env c k)]
      [(list 'let-port (? symbol? x) p o arg)
       (define ph (phases d p))
       (define kd (kind d p))
       (define opr (port-op d p o))
       (when (member kd '("append" "enqueue" "http_out"))
         (reject "EM-03" "~a: let-port ~a on ~a port ~a: a let-port on a request-kind port is not allowed (its result could feed a guard or the response, kind rule 7); requests are emit statements" name x kd p))
       (define want (if (> (ctx-optx c) 0) "in_tx" "pre_tx"))
       (unless (member want ph) (reject "port-call" "~a: let-port ~a reads port ~a at ~a; it declares ~a" name x p want ph))
       (expr! env arg)
       (when (and (equal? kd "control_read") (equal? (hash-ref opr 'out) "bool")) (set! flags (cons x flags)))
       (define fl (hash-ref (port-of d p) 'failure (hasheq)))
       (define fail-edges
         (if (equal? (hash-ref fl 'policy #f) "propagate")
             (list (cons 'port-failure (respond (list 'status (hash-ref fl 'status)) c)))
             '()))
       (new! 'req (list 'Port (u p) (u o) x) '() (cons (cons 'ok k) fail-edges) (ctx-stack c))]
      [(list 'read-one (? symbol? x) (? symbol? q) (list args ...) more ...) (read-node q args env c k (opt-or more) x)]
      [(list 'read-page (? symbol? x) (list (? symbol? q) args ...) more ...) (read-node q args env c k (opt-or more) x)]
      [(list 'decode-vocab (? symbol? x) _ label (list (? symbol? q) args ...) more ...)
       (expr! env label) (read-node q args env c k (opt-or more) x)]
      [(list 'when cnd ss ...) (expr! env cnd) (new! 'branch cnd '() (list (cons #t (el ss env c k)) (cons #f k)) (ctx-stack c))]
      [(list 'unless cnd ss ...) (expr! env cnd) (new! 'branch cnd '() (list (cons #t k) (cons #f (el ss env c k))) (ctx-stack c))]
      [(list 'if cnd s1 s2) (expr! env cnd) (new! 'branch cnd '() (list (cons #t (stmt s1 env c k)) (cons #f (stmt s2 env c k))) (ctx-stack c))]
      [(list 'tx cs ...)
       (define es (for/list ([x cs] #:when (and (pair? x) (eq? (car x) 'on-env)))
                    (match x [(list 'on-env (? symbol? e)) (unless (hash-ref (decls-envs d) e #f) (reject "error-case" "~a: on-env ~a: no such env-outcome" name e)) e])))
       (set! txn (add1 txn))
       (define t (format "tx~a" txn))
       (define inner (struct-copy ctx c [stack (cons t (ctx-stack c))] [optx (add1 (ctx-optx c))] [envs (remove-duplicates (append es (ctx-envs c)))]))
       ;; G2-DESIGN §5.2 item 5: under dry-run the commit is rewritten to sql-rollback. Under
       ;; (outer-tx) the op tx is a savepoint in the outer `dry` tx (DSL-KERNEL K9, terms.shen
       ;; (in (s dz))): it closes with a nested commit (a release) and `dry` rolls back, so no
       ;; commit is ever outermost; with no outer tx, the op tx's own commit is the rewritten one.
       ;; This keeps sql-begin/sql-commit tokens for the savepoint and relies on protocol-rules'
       ;; `outermost` treating a commit under an open `dry` as nested; the OE-DRY2 unit pins that.
       (define close (if (and (= (ctx-dry c) 1) (null? (ctx-stack c)))
                         (new! 'req (list 'Rollback t) (list (list 'sql-rollback t)) (list (cons 'ok k)) (ctx-stack inner))
                         (new! 'req (list 'Commit t) (list (list 'sql-commit t)) (list (cons 'ok k)) (ctx-stack inner))))
       (define body (el (tx-body s) env inner close))
       (new! 'req (list 'Begin t) (list (list 'sql-begin t)) (list (cons 'ok body)) (ctx-stack c))]
      [(list (and sp (or 'savepoint 'release 'rollback-to)) (? symbol? nm))
       (unless (in-tx? c) (reject "dml" "~a: ~a outside a transaction" name sp))
       (define tok (case sp [(savepoint) 'sql-savepoint] [(release) 'sql-release] [else 'sql-rollback-to]))
       (new! 'req (list (case sp [(savepoint) 'Savepoint] [(release) 'Release] [else 'RollbackTo]) nm)
             (list (list tok (symbol->string nm))) (list (cons 'ok k)) (ctx-stack c))]
      [(list 'lock (? symbol? x) (? symbol? l) key)
       (unless (hash-ref (decls-locks d) l #f) (reject "lock" "~a: no such lock-decl ~a" name l))
       (unless (in-tx? c) (reject "lock" "~a: lock ~a outside a transaction (A2)" name l))
       (expr! env key)
       (new! 'req (list 'Lock l x) (list (list 'lock l))
             (append (list (cons '(lock 1) k) (cons '(lock 0) k) (cons '(lock none) k)) (env-edges c)) (ctx-stack c))]
      [(list (or 'insert 'update-present 'update-dirty 'soft-delete 'delete) _ ...) (dml s env c k)]
      [(list 'emit p o arg (list 'phase ph))
       (define kd (kind d p))
       (port-op d p o)
       (unless (member kd '("append" "enqueue" "http_out"))
         (reject "port-call" "~a: emit on port ~a of kind ~a (a request kind: append, enqueue, http_out)" name p kd))
       (expr! env arg)
       (cond
         [(and (= (ctx-dry c) 1) (equal? (hash-ref (port-of d p) 'dry_run) "suppress")) k] ; dropped under dry-run
         [else
          (define fl (hash-ref (port-of d p) 'failure (hasheq)))
          (define fail-edges (if (equal? (hash-ref fl 'policy #f) "propagate")
                                 (list (cons 'port-failure (respond (list 'status (hash-ref fl 'status)) c))) '()))
          (new! 'req (list 'Port (u p) (u o) #f) (list (list 'emit (u p) (u o) (u ph)))
                (cons (cons 'ok k) fail-edges) (ctx-stack c))])]
      [(list 'swallow cs ...)
       (define catches (match (hash-ref (clauses cs) 'catches #f) [(list (and x (or 'sql 'throwable))) x]
                         [x (reject "swallow" "~a: swallow catches ~s" name x)]))
       (define defaults (for/list ([x cs] #:when (and (pair? x) (eq? (car x) 'default))) x))
       (for ([x defaults]) (match x [(list 'default (? symbol?) e) (expr! env e)]))
       (define body (filter (lambda (x) (not (and (pair? x) (memq (car x) '(as catches default))))) cs))
       (el body env (struct-copy ctx c [swallow (cons catches k)]) k)]
      [(list 'collect-errors (? symbol? v) cs ...)
       (define checks (for/list ([x cs] #:when (and (pair? x) (eq? (car x) 'check))) (cddr x)))
       (define then (append* (for/list ([x cs] #:when (and (pair? x) (eq? (car x) 'then))) (cdr x))))
       (define errs (box '()))
       ;; err chain: the remaining checks run, then the collected validation fail; built first
       (define err-end (new! 'stop 'collect-end '() '() (ctx-stack c)))
       (define (chain cks env ok?)
         (if (null? cks)
             (if ok? (el then env c k) err-end)
             (let* ([env2 (append (append-map binders (car cks)) env)]
                    [next-ok (and ok? (chain (cdr cks) env2 #t))]
                    [next-err (chain (cdr cks) env2 #f)])
               (el (car cks) env (struct-copy ctx c [check-err (cons next-err errs)]) (if ok? next-ok next-err)))))
       (define entry (chain checks env #t))
       (define es (remove-duplicates (unbox errs)))
       (unless (= (length es) 1) (reject "error-case" "~a: collect-errors ~a: its checks fail with ~a (one error expected)" name v es))
       (hash-set! nodes err-end (node err-end 'req (list 'Respond (list 'error (car es))) (rollbacks (ctx-stack c)) '() (ctx-stack c)))
       entry]
      ;; fail arguments are the error body's fields (literals, or the sql-err binder in (cause s))
      [(list 'fail (? symbol? e) args ...)
       (for ([a args]) (match a [(list 'cause (? symbol? x))
                                 (unless (binding env x) (reject "scope" "~a: unbound name ~a" name x))]
                                [(list 'cause x) (expr! env x)]
                                ;; other args are labels ((field status), (rule required)), not reads, so no
                                ;; scope check; but the sql-err binder may appear only under (cause s)
                                [(or (? symbol? x) (list (? symbol?) (? symbol? x)))
                                 (when (eq? (binding env x) 'sql-err)
                                   (reject "err-cooccur" "~a: the (on (sql-err ~a)) binder is read outside a (cause ~a) fail argument (QM-19)" name x x))]
                                [_ (void)]))
       (fail-target e c)]
      [(list 'abort _ ...) (respond (list 'abort) c)]
      [(list 'respond (? exact-integer? st) body _ ...)
       (when (> (ctx-optx c) 0) (reject "respond" "~a: respond inside an open transaction" name))
       (expr! env body) (respond (list 'status st) c)]
      [_ (reject "statement" "~a: statement not elaborated by op-elab: ~s" name (if (pair? s) (car s) s))]))
  ;; ---- the pipeline, then the body
  (define body (hash-ref h 'body (lambda () (reject "statement" "~a: no body" name))))
  (define steps (hash-ref h 'pipeline '()))
  (define c0 (ctx '() 0 0 '() #f #f))
  (define (pipe steps c)
    (match steps
      ['() (el body inputs c (stop "a path ends without respond or fail" (ctx-stack c)))]
      [(cons (list 'dry-run opts ...) rest)
       (define outer? (member '(outer-tx) opts))
       (define c1 (struct-copy ctx c [dry 1] [stack (if outer? (cons "dry" (ctx-stack c)) (ctx-stack c))]))
       (define live (pipe rest c))
       (define dry (let ([after (pipe rest c1)])
                     (if outer? (new! 'req (list 'Begin "dry") (list (list 'sql-begin "dry")) (list (cons 'ok after)) (ctx-stack c)) after)))
       (new! 'split 'dry '() (list (cons 0 live) (cons 1 dry)) (ctx-stack c))]
      [(cons (list (? symbol? st) opts ...) rest)
       (define fails (for/list ([o opts] #:when (and (pair? o) (memq (car o) '(on-fail on-missing on-forbidden on-deny))))
                       (match o [(list _ (? symbol? e)) (error-node e c)])))
       (define next (pipe rest c))
       (for/fold ([pc next]) ([f fails])
         (new! 'branch (list 'pipeline st) '() (list (cons #t pc) (cons #f f)) (ctx-stack c)))]))
  (define entry (pipe steps c0))
  (machine name entry nodes (remove-duplicates (reverse flags))))

(define (flag-names m) (machine-flags m))

;; ---------------------------------------------------------------- the emit <-> request-slot link
;; In every row, the emit tokens are exactly the row's request when it is a request-kind port op:
;; one (emit p o _) on a (Port p o) request of an append/enqueue/http_out port, none elsewhere.
(define (check-slot-link m d)
  (for ([(pc n) (machine-nodes m)])
    (define emits (filter (lambda (t) (eq? (car t) 'emit)) (node-tokens n)))
    (define want
      (match (node-req n)
        [(list 'Port p o _) (if (member (hash-ref (hash-ref (decls-ports d) p (hasheq)) 'kind #f) '("append" "enqueue" "http_out"))
                                (list p o) #f)]
        [_ #f]))
    (cond
      [want (unless (and (= (length emits) 1) (equal? (take (cdar emits) 2) want))
              (reject "slot-link" "~a pc ~a: request ~a carries emit tokens ~s (exactly its own expected)" (machine-op m) pc want emits))]
      [(pair? emits) (reject "slot-link" "~a pc ~a: emit tokens ~s on a row whose request ~s is no port request" (machine-op m) pc emits (node-req n))]))
  #t)

;; ---------------------------------------------------------------- exploration and judgments
;; 3-valued guard evaluation under a flag valuation and the path's lock facts
(define (guard e vals facts)
  (match e
    ['true #t] ['false #f]
    [(? symbol? x) (hash-ref vals x 'u)]
    [(list 'not a) (let ([v (guard a vals facts)]) (if (eq? v 'u) 'u (not v)))]
    [(list 'and as ...) (let ([vs (map (lambda (a) (guard a vals facts)) as)])
                          (cond [(memq #f vs) #f] [(memq 'u vs) 'u] [else #t]))]
    [(list 'or as ...) (let ([vs (map (lambda (a) (guard a vals facts)) as)])
                         (cond [(memq #t vs) #t] [(memq 'u vs) 'u] [else #f]))]
    [(list 'some-is (? symbol? x) (? exact-integer? k))
     (match (assq x facts) [(cons _ v) (and (exact-integer? v) (= v k))] [#f 'u])]
    [_ 'u]))

(define max-states 400000)

;; -> (values programs responses states): programs maps each distinct token program to its dry
(define (explore m d dry vals legacy-dry?)
  (define nodes (machine-nodes m))
  (define seen (make-hash))
  (define programs (make-hash))
  (define responses (make-hash))
  (let loop ([work (list (list (machine-entry m) '() #f '()))])
    (unless (null? work)
      (define st (car work))
      (cond
        [(hash-ref seen st #f) (loop (cdr work))]
        [else
         (hash-set! seen st #t)
         (when (> (hash-count seen) max-states) (reject "bound" "~a: more than ~a path states" (machine-op m) max-states))
         (match-define (list pc toks snap facts) st)
         (define n (hash-ref nodes pc))
         (define stack (node-stack n))
         (define (go pc2 toks2 snap2 facts2) (list pc2 toks2 snap2 facts2))
         (define nexts
           (case (node-kind n)
             [(stop) (reject "respond" "~a: ~a (dry=~a)" (machine-op m) (node-req n) dry)]
             [(split) (list (go (cdr (assv dry (node-edges n))) toks snap facts))]
             [(branch)
              (define v (guard (node-req n) vals facts))
              (for/list ([e (node-edges n)] #:when (or (eq? v 'u) (eq? (car e) v)))
                (go (cdr e) toks snap facts))]
             [else
              (define req (node-req n))
              (define read? (eq? (car req) 'Query))
              (define place? (and read? (pair? stack) (not snap)))
              (when (and (eq? (car req) 'Lock) snap (not (and legacy-dry? (= dry 1))))
                (reject "sql-snapshot"
                        "~a: lock ~a follows the transaction's read view (sql-snapshot at the first in-transaction read) on a dry=~a path, and no legacy-snapshot declares it (C4)"
                        (machine-op m) (cadr req) dry))
              (define toks2 (append (reverse (node-tokens n)) (if place? '((sql-snapshot)) '()) toks))
              ;; the read view ends with the outermost transaction
              (define closes? (and (memq (car req) '(Commit Rollback)) (= (length stack) 1)))
              (define snap2 (and (not closes?) (or snap place?)))
              (cond
                [(eq? (car req) 'Respond)
                 (hash-set! programs (reverse toks2) #t)
                 (hash-set! responses (cadr req) #t)
                 '()]
                [else
                 (for/list ([e (node-edges n)])
                   (define facts2 (match (car e) [(list 'lock v) (cons (cons (caddr req) v) facts)] [_ facts]))
                   (go (cdr e) toks2 snap2 facts2))])]))
         (loop (append nexts (cdr work)))])))
  (values programs responses (hash-count seen)))

(define (protocol-tokens prog)
  (for/list ([t prog] #:unless (memq (car t) '(sql-snapshot lock)))
    (match t
      [(list 'emit p o ph) (list "emit" p o ph)]
      [(list a x) (list (symbol->string a) x)])))

;; check one op of a module; -> a summary hash
(define (op-check d op)
  (define m (op-elab d op))
  (check-slot-link m d)
  (define name (machine-op m))
  (define legacy-dry? (and (member (cons name 'dry-run) (decls-snapshots d)) #t))
  (define dries (if (for/or ([(pc n) (machine-nodes m)]) (eq? (node-kind n) 'split)) '(0 1) '(0)))
  (define flags (machine-flags m))
  (when (> (length flags) 12) (reject "bound" "~a: ~a flags (at most 12 are quantified)" name (length flags)))
  (define ports (hash-values (decls-ports d)))
  (define all-programs (make-hash))
  (define all-responses (make-hash))
  (define states 0)
  (define nvals 0)
  (for* ([dry dries]
         [bits (in-range (expt 2 (length flags)))])
    (define vals (for/hasheq ([f flags] [i (in-naturals)]) (values f (bitwise-bit-set? bits i))))
    (define-values (ps rs n) (explore m d dry vals legacy-dry?))
    (set! nvals (add1 nvals))
    (set! states (+ states n))
    (for ([p (in-hash-keys ps)]) (hash-set! all-programs p #t))
    (for ([r (in-hash-keys rs)]) (hash-set! all-responses r #t)))
  ;; the phase judgment, once per distinct token program
  (for ([p (in-hash-keys all-programs)])
    (with-handlers ([exn:diagnostic?
                     (lambda (e) (reject "phase" "~a: ~a on ~s" name (hash-ref (exn:diagnostic-payload e) 'reason) p))])
      (check-protocol (protocol-tokens p) ports)))
  (hasheq 'op name 'pcs (for/sum ([(pc n) (machine-nodes m)]) (if (eq? (node-kind n) 'req) 1 0))
          'valuations nvals 'states states 'programs (hash-count all-programs)
          'program-list (sort (map (lambda (p) (format "~s" p)) (hash-keys all-programs)) string<?)
          'responses (sort (map (lambda (r) (format "~a" r)) (hash-keys all-responses)) string<?)
          'machine m))

(define (op-check-forms forms)
  (define d (collect-decls forms))
  (for/list ([f forms] #:when (and (pair? f) (eq? (car f) 'op))) (op-check d f)))

;; every op's token programs as op-check explores them (every flag valuation and dry value), without
;; the slot-link and phase judgments: G2S-03b b-op (g2s-kx.rkt suite op) compares the hand-translated
;; token programs of the eff twins with these. Placed after every mutant hunk of this file.
(define (op-programs-forms forms)
  (define d (collect-decls forms))
  (for/list ([f forms] #:when (and (pair? f) (eq? (car f) 'op)))
    (define m (op-elab d f))
    (define legacy-dry? (and (member (cons (machine-op m) 'dry-run) (decls-snapshots d)) #t))
    (define dries (if (for/or ([(pc n) (machine-nodes m)]) (eq? (node-kind n) 'split)) '(0 1) '(0)))
    (define flags (machine-flags m))
    (define all (make-hash))
    (for* ([dry dries] [bits (in-range (expt 2 (length flags)))])
      (define vals (for/hasheq ([f flags] [i (in-naturals)]) (values f (bitwise-bit-set? bits i))))
      (define-values (ps rs n) (explore m d dry vals legacy-dry?))
      (for ([p (in-hash-keys ps)]) (hash-set! all p #t)))
    (cons (machine-op m) (hash-keys all))))
(provide op-programs-forms)

;; DSL-KERNEL K8 statement typing (A6; the G2S-07 phase-index twin): an (on (sql-err s)) arm starts at
;; (err D), where only fail, abort or rollback-to is a statement; anything else (a DML statement, a
;; let, an emit) would run after the SQL error and before any rollback. An empty arm falls through
;; to the A6 stop. -> the on clause, unchanged.
(define (err-phase name on)
  (match on
    [(list 'on (list 'sql-err _) (cons (? symbol? h) _) _ ...)
     #:when (not (memq h '(fail abort rollback-to)))
     (reject "err-phase" "~a: ~a at (err D): after an SQL error only fail, abort or rollback-to (DSL-KERNEL K8, A6)" name h)]
    [_ on]))

(module+ main
  (run-cli "op-elab"
           (lambda ()
             (define path (vector-ref (current-command-line-arguments) 0)) ; run-cli has removed --json
             (for ([r (op-check-forms (sir-module-forms (dsl-read-file path)))])
               (printf "OP ~a pcs=~a valuations=~a states=~a programs=~a responses=~a\n"
                       (hash-ref r 'op) (hash-ref r 'pcs) (hash-ref r 'valuations) (hash-ref r 'states)
                       (hash-ref r 'programs) (hash-ref r 'responses)))
             (printf "PASS op-elab: ~a\n" path))))

(module+ test
  (require rackunit racket/runtime-path racket/file racket/string)
  (define-runtime-path c7-path "../../specs/c7-shaped.g2s.shen")
  (define c7 (sir-module-forms (dsl-read-file c7-path)))
  (define (rule-of forms)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))])
      (op-check-forms forms)
      'pass))
  ;; a small synthetic module: PIPE, BODY, the ev port's dry-run policy and extra forms are filled in
  (define (mod #:pipe [pipe "(authenticate public-api (on-fail bad))"] #:body body #:dry [dry "suppress"] #:extra [extra ""]
               #:sql [sql "(sql-errors rejected (too-long bad-string not-null out-of-range bad-date dup-key fk-missing))"])
    (sir-module-forms
     (dsl-read
      (string->bytes/utf-8
       (string-append
        "(spec-module t (language g2s 1))\n"
        "(type pid (int 32 signed (min 1)))\n"
        "(type name10 (text (len 10 char) utf8mb4 utf8mb4_unicode_ci))\n"
        "(http-error bad (status 400)) (http-error busy (status 422)) (http-error conflict (status 409))\n"
        "(http-error rejected (status 400)) (http-error toolong (status 422))\n"
        sql "\n"
        "(env-outcome deadlock (post-state tx-rolled-back) (map conflict))\n"
        "(lock-decl lk (template \"k:~a\" pid) (timeout-s 30) (scope server) (lifetime outermost-tx) (reentrant counted) (sqlite unsupported))\n"
        "(port flags (kind control-read) (sync sync) (op enabled (in pid) (out bool)) (phase pre-tx in-tx)\n"
        "  (failure (propagate 500)) (memo per-request) (dry-run execute) (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))\n"
        "(port clock (kind control-read) (sync sync) (op now (in unit) (out instant)) (phase pre-tx)\n"
        "  (failure (propagate 500)) (dry-run execute) (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))\n"
        "(port audit (kind append) (sync sync) (op put (in pid) (out bool) (max-per-step 1)) (phase pre-tx)\n"
        "  (failure swallow) (idempotency none) (dry-run execute) (scope-key tenant) (delivery best-effort) (model append-log) (verify forall-valuations))\n"
        "(port ev (kind enqueue) (sync async) (op put (in (record (id pid))) (out unit)) (phase post-commit post-handler)\n"
        "  (failure swallow) (requires-sweeper true) (idempotency none) (dry-run " dry ") (scope-key tenant)\n"
        "  (delivery best-effort) (model scripted-fanout) (verify forall-valuations))\n"
        "(table t (db tenant) (columns (id pid not-null) (name name10 null)))\n"
        "(query q-get (db tenant) (params (p pid)))\n"
        extra "\n"
        "(op o (route post \"/x\") (pipeline " pipe ") (input (p pid (in path)))\n"
        "  (body " body "))\n")))))
  (define ok-body "(let-port f flags enabled p) (tx (on-env deadlock) (when f (lock got lk p) (unless (some-is got 1) (fail busy))) (read-one r q-get (p)) (insert ins t (values (id p)) (on (sql-err s) (fail rejected (cause s))))) (emit ev put (record (id ins.last-id)) (phase post-commit)) (respond 201 ins.last-id)")

  ;; ---- acceptance: the synthetic C7-shaped op (flag-gated lock, MAX reads, insert, outbox
  ;; INSERT + in-tx kick, commit, reload) elaborates and checks, every flag valuation quantified
  (define r (car (op-check-forms c7)))
  (check-equal? (hash-ref r 'op) 'c7-create-issue)
  (check-equal? (sort (flag-names (hash-ref r 'machine)) symbol<?) '(fa fb im show wh))
  (check-equal? (hash-ref r 'valuations) 64 "2^5 flag valuations x dry in {0, 1}")
  (check-true (> (hash-ref r 'pcs) 50))
  (for ([resp '("(status 201)" "(error lock-busy)" "(error write-conflict)" "(error db-rejected)" "(error validation)"
                "(error unauthorized)" "(error not-found-ctl)" "(error server-error)")])
    (check-not-false (member resp (hash-ref r 'responses)) resp))
  (define progs (map (lambda (s) (read (open-input-string s))) (hash-ref r 'program-list)))
  (define (dry? p) (and (pair? p) (equal? (car p) '(sql-begin "dry"))))
  ;; dry = 1: the op tx is a savepoint in the outer tx (its close a nested commit), the outer tx
  ;; rolls back last, so no commit is outermost; the suppressed kick is dropped; and the read view
  ;; precedes the lock (allowed by the module's legacy-snapshot only)
  (for ([p progs] #:when (dry? p))
    (check-equal? (last p) '(sql-rollback "dry"))
    (check-false (member '(sql-commit "dry") p))
    (check-false (assq 'emit p)))
  (check-not-false (member '((sql-begin "dry") (sql-snapshot) (sql-begin "tx2") (lock seq-lock) (sql-commit "tx2") (sql-rollback "dry")) progs)
                   "dry = 1, 201: the op tx releases inside dry, so the reload sees its row")
  (check-not-false (member '((sql-begin "dry") (sql-snapshot) (sql-begin "tx2") (lock seq-lock) (sql-rollback "tx2") (sql-rollback "dry")) progs))
  ;; dry = 0: the lock comes first in the tx, the read view after it; the kick is in the tx
  (check-not-false (member '((sql-begin "tx1") (lock seq-lock) (sql-snapshot) (emit "issue_events" "created" "legacy_in_tx") (sql-commit "tx1")) progs))
  (check-not-false (member '((sql-begin "tx1") (sql-snapshot) (emit "issue_events" "created" "legacy_in_tx") (sql-commit "tx1")) progs))
  (check-not-false (member '((sql-begin "tx1") (lock seq-lock) (sql-rollback "tx1")) progs) "the lock-busy path")
  (check-true (check-slot-link (hash-ref r 'machine) (collect-decls c7)))

  ;; ---- QM-48 (G2-39′ -> G2-34, Critic C4): a pre-lock read view without `legacy` is rejected
  (define c7-no-legacy (filter (lambda (f) (not (eq? (car f) 'legacy-snapshot))) c7))
  (check-equal? (rule-of c7-no-legacy) "sql-snapshot"
                "QM-48: the dry-run read view before GET_LOCK must be rejected without legacy-snapshot")
  ;; the declaration covers dry = 1 only: the same order on a dry = 0 path is rejected
  (define live-read-first "(tx (read-one r q-get (p)) (lock got lk p) (insert ins t (values (id p)))) (respond 201 p)")
  (check-equal? (rule-of (mod #:pipe "(dry-run (header \"X\") (outer-tx))" #:body live-read-first
                              #:extra "(legacy-snapshot o dry-run (why \"t\"))"))
                "sql-snapshot" "QM-48: a legacy-snapshot dry-run declaration must not cover a dry = 0 path")
  (check-equal? (rule-of (mod #:body "(tx (lock got lk p) (read-one r q-get (p)) (insert ins t (values (id p)))) (respond 201 p)")) 'pass)
  (check-equal? (rule-of (mod #:body ok-body)) 'pass)

  ;; ---- EM-03 (kind rule 7) at the use site: an append result read by let-port feeds a guard
  (check-equal? (rule-of (mod #:body "(let-port a audit put p) (when a (fail bad)) (respond 201 p)")) "EM-03"
                "EM-03: an append-kind result fed to a guard must be rejected")

  ;; ---- the emit-token <-> request-slot link (G2-29 advisory, protocol-rules.rkt:80)
  (define d0 (collect-decls (mod #:body ok-body)))
  (define (one-node req toks) (machine 'o 1 (make-hasheq (list (cons 1 (node 1 'req req toks '() '())))) '()))
  (check-true (check-slot-link (one-node '(Port "ev" "put" #f) '((emit "ev" "put" "post_commit"))) d0))
  (for ([bad (list (one-node '(Port "ev" "put" #f) '())
                   (one-node '(Port "ev" "put" #f) '((emit "ev" "put" "post_commit") (emit "ev" "put" "post_commit")))
                   (one-node '(Query q-get r) '((emit "ev" "put" "post_commit")))
                   (one-node '(Port "flags" "enabled" f) '((emit "ev" "put" "post_commit"))))])
    (check-equal? (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))]) (check-slot-link bad d0))
                  "slot-link" (format "OE-SLOT1: an emit token without its request, or a request without its token, must be rejected: ~s" (node-req (hash-ref (machine-nodes bad) 1)))))

  ;; ---- the dry-run commit -> rollback rewrite (G2-DESIGN §5.2 item 5; G2-29 advisory)
  (define post-emit "(tx (insert ins t (values (id p)))) (emit ev put (record (id ins.last-id)) (phase post-commit)) (respond 201 p)")
  (check-equal? (rule-of (mod #:pipe "(dry-run (header \"X\"))" #:body post-emit #:dry "execute")) "phase"
                "OE-DRY1: under dry-run the op's commit is a rollback, so an executed post_commit emit must be rejected")
  (check-equal? (rule-of (mod #:pipe "(dry-run (header \"X\") (outer-tx))" #:body post-emit #:dry "execute")) "phase")
  (check-equal? (rule-of (mod #:pipe "(dry-run (header \"X\"))" #:body post-emit #:dry "suppress")) 'pass)
  ;; OE-DRY2: the outer-tx encoding keeps sql-begin/sql-commit for the op tx (a savepoint in `dry`);
  ;; protocol-rules must treat that commit as nested (not outermost), or dry-run would persist
  (check-false (outermost? '("dry")) "OE-DRY2: a commit under an open dry tx is not outermost")
  (check-exn exn:diagnostic?
             (lambda () (check-protocol '(("sql-begin" "dry") ("sql-begin" "tx2") ("sql-commit" "tx2") ("emit" "ev" "put" "post_commit") ("sql-rollback" "dry"))
                                        (hash-values (decls-ports d0))))
             "OE-DRY2: a post_commit emit after the op tx's commit nested in dry must be rejected")
  (check-equal? (rule-of (mod #:body post-emit #:dry "execute")) 'pass)

  ;; ---- err-cooccur (QM-19) on a DML statement with no handler: the module's sql-errors map
  (define ins-no-on "(tx (insert ins t (values (id p) (name (ctor some \"a\"))))) (respond 201 p)")
  (check-equal? (rule-of (mod #:body ins-no-on #:sql "(sql-errors rejected (dup-key fk-missing not-null out-of-range too-long))")) 'pass)
  (check-equal? (rule-of (mod #:body ins-no-on #:sql "(sql-errors rejected (dup-key fk-missing not-null out-of-range)) (sql-errors toolong (too-long))"))
                "err-cooccur")
  (check-equal? (rule-of (mod #:body ins-no-on #:sql "(sql-errors rejected (dup-key fk-missing not-null out-of-range))")) "err-cooccur"
                "an unmapped reachable class")
  ;; E4: under (prepares emulated) bad-param is reachable on every DML statement
  (define emulated "(session s0 (server \"8.0.46\") (charset utf8mb4) (collation utf8mb4_unicode_ci) (sql-mode strict) (time-zone \"+00:00\") (isolation repeatable-read) (max-execution-time 0) (prepares emulated) (status assumed))")
  (check-equal? (rule-of (mod #:body ins-no-on #:extra emulated #:sql "(sql-errors rejected (dup-key fk-missing not-null out-of-range too-long bad-param))")) 'pass)
  (check-equal? (rule-of (mod #:body ins-no-on #:extra emulated #:sql "(sql-errors rejected (dup-key fk-missing not-null out-of-range too-long)) (sql-errors toolong (bad-param))"))
                "err-cooccur" "E4: bad-param mapped to a different response must be rejected under emulated prepares")
  (check-equal? (rule-of (mod #:body ins-no-on #:extra emulated #:sql "(sql-errors rejected (dup-key fk-missing not-null out-of-range too-long))"))
                "err-cooccur" "E4: bad-param left unmapped must be rejected under emulated prepares")
  ;; QM-19 through the elaborator: an (on (sql-err s)) arm is one handler; it may not branch on s
  ;; (the arm continues after rollback-to, so the K8 err-phase rule does not stop it first; the same
  ;; bodies at (err D) itself are rejected by err-phase, below)
  (define (arm body) (string-append "(tx (savepoint sp) (insert ins t (values (id p) (name (ctor some \"a\"))) (on (sql-err s) (rollback-to sp) " body "))) (respond 201 p)"))
  (define (arm0 body) (string-append "(tx (insert ins t (values (id p) (name (ctor some \"a\"))) (on (sql-err s) " body "))) (respond 201 p)"))
  (define qm19-sql "(sql-errors rejected (too-long not-null out-of-range dup-key fk-missing))")
  (for ([b (list "(if (has s (enum too-long)) (fail toolong) (fail rejected))"
                 "(when (has s (enum too-long)) (fail toolong)) (fail rejected)"
                 "(let z s) (fail rejected)"
                 "(fail rejected (cause (pick s)))"
                 "(fail rejected s)"
                 "(fail rejected (detail s))")])
    (check-equal? (rule-of (mod #:body (arm b) #:sql qm19-sql)) "err-cooccur"
                  (format "QM-19: an on-arm that reads its sql-err binder outside (cause s) must be rejected: ~a" b)))
  (for ([b (list "(if (has s (enum too-long)) (fail toolong) (fail rejected))"
                 "(when (has s (enum too-long)) (fail toolong)) (fail rejected)"
                 "(let z s) (fail rejected)")])
    (check-equal? (rule-of (mod #:body (arm0 b) #:sql qm19-sql)) "err-phase"
                  (format "OE-ERR1: only fail, abort or rollback-to at (err D): ~a" b)))
  (check-equal? (rule-of (mod #:body (arm "(fail rejected (cause s))") #:sql qm19-sql)) 'pass)
  (check-equal? (rule-of (mod #:body (arm0 "(fail rejected (cause s))") #:sql qm19-sql)) 'pass)
  (check-equal? (rule-of (mod #:body (arm "(fail rejected (cause q))") #:sql qm19-sql)) "scope")
  ;; the where predicate of a DML statement in the arm is a read too (G2S-LANGUAGE §5A resolves the binder there)
  (check-equal? (rule-of (mod #:body "(tx (savepoint sp) (insert ins t (values (id p) (name (ctor some \"a\"))) (on (sql-err s) (rollback-to sp) (update-present u t (where (has s (enum too-long))) (assign (name (ctor some \"b\")))) (when (= u.affected 1) (fail toolong)) (fail rejected)))) (respond 201 p)" #:sql qm19-sql))
                "err-cooccur" "QM-19: an arm may not branch on s through a where predicate")
  ;; where predicates are scope-checked: columns of the table and bound names only
  (check-equal? (rule-of (mod #:body "(tx (update-present u t (where (= id zz)) (assign (name (ctor some \"b\"))))) (respond 201 p)")) "scope")
  (check-equal? (rule-of (mod #:body "(tx (update-present u t (where (= id p)) (assign (name (ctor some \"b\"))))) (respond 201 p)")) 'pass)

  ;; ---- error cases, scope, port calls, locks, A6, respond
  (check-equal? (rule-of (mod #:body "(fail nope)")) "error-case")
  (check-equal? (rule-of (mod #:body "(respond 201 q)")) "scope")
  (check-equal? (rule-of (mod #:body "(let-port x nope enabled p) (respond 201 p)")) "port-call")
  (check-equal? (rule-of (mod #:body "(tx (let-port n clock now unit) (insert ins t (values (id p)))) (respond 201 p)")) "port-call"
                "clock is pre-tx only")
  (check-equal? (rule-of (mod #:pipe "(dry-run (header \"X\") (outer-tx))" #:body "(let-port n clock now unit) (respond 201 p)")) 'pass
                "the dry-run outer tx stands where the body starts (terms.shen)")
  (check-equal? (rule-of (mod #:body "(lock got lk p) (respond 201 p)")) "lock")
  (check-equal? (rule-of (mod #:body "(emit flags enabled p (phase post-commit)) (respond 201 p)")) "port-call")
  (check-equal? (rule-of (mod #:body "(tx (insert ins t (values (id p)) (on (sql-err s)))) (respond 201 p)")) "respond" "A6")
  ;; EM-LP2 (G2S-07 row): specs/c7-shaped.g2s.shen with (legacy-phase in-tx) deleted from issue-events
  ;; fails check: its in-tx kick is then an in-tx emit on a port without legacy_phase (EM-LP1)
  (let* ([src (file->string c7-path)]
         [cut (string-replace src "(phase post-commit) (legacy-phase in-tx)" "(phase post-commit)" #:all? #f)])
    (check-not-equal? cut src)
    (check-equal? (rule-of (sir-module-forms (dsl-read (string->bytes/utf-8 cut)))) "phase"
                  "EM-LP2: c7 without (legacy-phase in-tx) on issue-events must fail check"))
  ;; the G2S-07 phase-index twin (DSL-KERNEL K8): a statement at (err D) other than fail, abort or
  ;; rollback-to is rejected; after rollback-to the arm is at (in D) again
  (check-equal? (rule-of (mod #:body "(tx (insert ins t (values (id p)) (on (sql-err s) (let z p)))) (respond 201 p)")) "err-phase"
                "OE-ERR1: a let after sql-err")
  (check-equal? (rule-of (mod #:body "(tx (insert ins t (values (id p)) (on (sql-err s) (insert i2 t (values (id p))) (fail rejected)))) (respond 201 p)"))
                "err-phase" "OE-ERR1: a DML statement after sql-err")
  (check-equal? (rule-of (mod #:body "(tx (savepoint sp) (insert ins t (values (id p)) (on (sql-err s) (rollback-to sp) (insert i2 t (values (id p))) (fail rejected)))) (respond 201 p)"))
                'pass "a DML statement after rollback-to")
  (check-equal? (rule-of (mod #:body "(let x p)")) "respond" "a path ends without a response")
  (check-equal? (rule-of (mod #:body "(tx (insert ins t (values (id p))) (respond 201 p))")) "respond")
  (check-equal? (rule-of (mod #:body "(tx (insert ins t (values (nope p)))) (respond 201 p)")) "dml")
  (check-equal? (rule-of (mod #:body "(tx (on-env nope) (insert ins t (values (id p)))) (respond 201 p)")) "error-case"))
