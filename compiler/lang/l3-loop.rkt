#lang racket/base
;; l3-loop: the L3 harness (G2S-07; G2S-DAG row G2S-07, OPEN 9 "L3 loop" answered yes, DECIDE:89;
;; INTEGRATION §6.2 L3; design C §3.2). tcb-report class: untrusted. It is a test-only stepping loop,
;; not the G4 perform loop: it runs the op of a DSL module over a scripted environment and writes the
;; Req trace, the response and the post-state; g2s-kx.rkt --suite l3 compares it with sir-eval's
;; reading of the same source (lang/shen/sir-eval/op.shen), byte for byte.
;;
;;   racket compiler/lang/l3-loop.rkt prep OUTDIR [VARIANT]
;;     VARIANT as-is (default) runs specs/c7-shaped.g2s.shen; dev-4224 runs it with the deviation
;;     dev-4224 applied (its replace forms, K11: each target occurs once). Writes OUTDIR/l3.g2s.shen
;;     (the module text Shen reads), OUTDIR/l3.data.shen (sir-eval's l2.*/l3.* globals: the DML
;;     schema, the seeded database, the literal keys, the cases) and OUTDIR/l3.expected (this loop's
;;     lines). Prints "L3-CORPUS cases=N sha256=S", one "L3-TRACE ID status=S tables=T" per replayed
;;     trace (S, T as recorded), one "L3-SKIP ID REASON" per trace not replayed, and
;;     "L3-MACHINE ok=N" when every case's Req trace is a path of op-elab's op machine (else
;;     "L3-MACHINE MISMATCH case ...", exit 1).
;;   racket compiler/lang/l3-loop.rkt vendor ISSUES.jsonl MANIFEST.json OUT.json
;;     Copies the POST /issues traces of fg-f4's traces/issues.jsonl, reduced to the fields the
;;     translator reads, into OUT.json with the source sha256 and the manifest's aurora_equivalent.
;;
;; The loop. Each statement of the op body (dsl-read S-IR) is run in order. Every Req is answered:
;; a Query by q-interp (Q-conc, the hand-written Q-IR twins of lang/shen/kx/l2/c7-queries.json), a
;; Dml by q-interp's q-dml, a Port by the script (flag valuation, port answers, a port failure), a
;; Lock by the script (1, 0 or NULL). The pipeline steps are guards answered by the script. The same
;; Req sequence is then walked through op-elab's op machine (G2-34) for the case's dry value: each
;; Req must be a req node reachable through branch nodes, with the Resp edge the loop took, and the
;; emit's (emit P O PHASE) token; so the trace is a path of the elaborated machine ("k-step over the
;; op machine").
;; Text: values are Racket strings; equality under a collation is q-coll's coll-key (the codec key;
;; sir-eval gets the same keys precomputed, DECIDE OPEN 9). trim must not change a value (the inputs
;; arrive decoded, codec-ref's job): a trim that would is refused on both sides (a common-mode limit).
(require racket/list racket/string racket/match racket/file racket/port racket/runtime-path racket/promise json file/sha1
         "../q-schema.rkt"
         (only-in "../q-interp.rkt" dtable dcol dtable-name dtable-cols dcol-name dcol-type dcol-charset q-dml q-identity-sync)
         (only-in "../q-dom.rkt" Q-conc run-q-conc)
         (only-in "../q-coll.rkt" coll-named coll-width coll-key)
         (only-in "l2-diff.rkt" dml-schema text-val shen-int sl sl* show-text)
         "dsl-read.rkt" "op-elab.rkt" (only-in "g2s-decl.rkt" read-shen-forms bracket? bracket-items)
         (only-in "inv-x1.rkt" cview x3-line x3-invariants x1-op-check)
         (only-in "../diagnostics.rkt" exn:diagnostic? exn:diagnostic-payload)
         (only-in "../effect-sig.rkt" sir->ports) (only-in "../protocol-rules.rkt" check-protocol))
(provide run-case l3-cases)

(define-runtime-path here ".")
(define root (simplify-path (build-path here 'up 'up)))
(define (R . ps) (apply build-path root ps))
(define l3dir (R "lang" "shen" "kx" "l3"))

(struct refuse-exn (msg))
;; the fixture is read on first use, so loading the module (raco test in kir) reads no file
(define-syntax-rule (define/lazy (name) e) (define name (let ([p (delay e)]) (lambda () (force p)))))
(define (refuse fmt . a) (raise (refuse-exn (apply format fmt a))))

;; ---------------------------------------------------------------- the module and its variant
(define c7-path (R "specs" "c7-shaped.g2s.shen"))
(define (variant-text v)
  (define src (file->string c7-path))
  (match v
    ["as-is" src]
    [(or "dev-4224" "dev-4228-fix") (apply-deviation src (string->symbol v))]
    [_ (error 'l3-loop "variant as-is | dev-4224 | dev-4228-fix")]))
;; G2S-08′ X3: the (about ...) of the invariants each variant's cases are read against (none for dev-4224)
(define (variant-about v)
  (match v
    ["as-is" '(op c7-create-issue)]
    ["dev-4228-fix" '(op c7-create-issue (deviation dev-4228-fix))]
    [_ #f]))
(define x3-about (make-parameter #f))
;; the tenant params X3 reads as set (both sides: concrete-view here, l3.x3-tparams in inv.shen);
;; only the prep label as-is+name-index sets one. The loop does not apply the index then: the op never
;; reads the param, so only the X3 lines of the claims that assume it change (n4, n5)
(define x3-tparams (make-parameter '()))
;; a replayed X1 model brings its own seeded database (G2S-08′); else the fixture's
(define case-db0 (make-parameter #f))
(define (the-db0) (or (case-db0) (db0)))
;; a deviation's (replace OLD NEW) forms, applied as forms to its op (K11: OLD occurs once)
(define (apply-deviation src dev)
  (define forms (read-shen-forms (string->bytes/utf-8 src)))
  (define d (for/first ([f forms] #:when (and (pair? f) (eq? (car f) 'deviation) (eq? (cadr f) dev))) f))
  (define reps (for/list ([c (cddr d)] #:when (and (pair? c) (eq? (car c) 'replace))) (cdr c)))
  (define (subst x old new) (cond [(equal? x old) new] [(pair? x) (map (lambda (y) (subst y old new)) x)] [else x]))
  (define out
    (for/list ([f forms])
      (if (and (pair? f) (eq? (car f) 'op))
          (for/fold ([g f]) ([r reps]) (subst g (car r) (cadr r)))
          f)))
  ;; printed back through dsl-read's printer conventions: forms only, comments dropped
  (string-join (for/list ([f out]) (form->text f)) "\n"))
(define (form->shen x) (if (pair? x) (sl* (map form->shen x)) (format "~a" x)))
(define (form->text x)
  (cond [(pair? x) (string-append "(" (string-join (map form->text x) " ") ")")]
        [(null? x) "()"]
        [(string? x) (string-append "\"" x "\"")]
        [(eq? x #t) "true"] [(eq? x #f) "false"]
        [(bracket? x) (string-append "[" (string-join (map form->text (bracket-items x)) " ") "]")]
        [else (format "~a" x)]))

;; ---------------------------------------------------------------- fixture
(define/lazy (fixture) (call-with-input-file (build-path l3dir "c7-l3.json") read-json))
(define/lazy (coll) (string->symbol (hash-ref (fixture) 'collation)))
(define/lazy (dschema) (dml-schema (build-path l3dir "c7-dschema.json") (hash-ref (fixture) 'keys)))
(define/lazy (qschema) (load-q-schema (R "lang" "shen" "kx" "l2" "c7-schema.json")))
(define/lazy (qir) (for/hash ([q (hash-ref (call-with-input-file (R "lang" "shen" "kx" "l2" "c7-queries.json") read-json) 'queries)])
              (values (string->symbol (hash-ref q 'name)) q)))
(define (jv v) (cond [(eq? v 'null) 'null] [else v]))
(define/lazy (db0)
  (q-identity-sync
   (dschema)
   (for/hash ([tb (dschema)])
     (values (dtable-name tb) (for/list ([r (hash-ref (hash-ref (fixture) 'seed) (string->symbol (dtable-name tb)) '())]) (map jv r))))))

;; ---------------------------------------------------------------- the module's declarations
(struct md (forms op types fns fmts queries ports))
(define (load-module text)
  (define forms (sir-module-forms (dsl-read (string->bytes/utf-8 text))))
  (define (heads h) (for/list ([f forms] #:when (and (pair? f) (eq? (car f) h))) f))
  (define op (car (heads 'op)))
  (md forms op
     (for/hash ([f (heads 'type)]) (values (cadr f) (caddr f)))
     (for/hash ([f (heads 'fn)]) (values (cadr f) f))
     (for/hash ([f (heads 'formatter)]) (values (cadr f) f))
     (for/hash ([f (heads 'query)]) (values (cadr f) f))
     (for/hash ([f (heads 'port)]) (values (cadr f) f))))
(define (clause k cs) (for/first ([c cs] #:when (and (pair? c) (eq? (car c) k))) (cdr c)))

;; ---------------------------------------------------------------- values
;; int, string (text), 'null, #t/#f, 'unit; a record is (rec (name . v) ...)
(define (show v)
  (cond [(eq? v 'null) "NULL"] [(eq? v #t) "true"] [(eq? v #f) "false"] [(eq? v 'unit) "unit"]
        [(exact-integer? v) (number->string v)]
        [(string? v) (show-text v)]
        [else (refuse "a value with no line form ~s" v)]))
(define (key-of s) (coll-key (coll) s))
(define (text=? a b) (equal? (key-of a) (key-of b)))
(define ws '(#\space #\tab #\newline #\return #\nul #\vtab))
(define (trim-text s) (string-trim s (lambda (c) (memv c ws)) #:repeat? #t))
(define (strim s)
  (define t (list->string (let loop ([cs (string->list s)]) (if (and (pair? cs) (memv (car cs) ws)) (loop (cdr cs)) cs))))
  (list->string (reverse (let loop ([cs (reverse (string->list t))]) (if (and (pair? cs) (memv (car cs) ws)) (loop (cdr cs)) cs)))))

;; a formatter applied (the loop's reading; also X1-OP's, below)
(define fmt-outputs (make-parameter #f))   ; a box collecting the formatter outputs of a prep run
(define (call-fmt fm vs)
  (define r (call-fmt* fm vs))
  (when (and (fmt-outputs) (string? r)) (set-box! (fmt-outputs) (cons r (unbox (fmt-outputs)))))
  r)
(define (call-fmt* fm vs)
  (match-define (list 'formatter _ (list (list ps _) ...) _ body _ ...) fm)
  (define b (map cons ps vs))
  (let fe ([e body])
    (match e
      [(? string? x) x]
      [(? exact-integer? n) n]
      [(? symbol? x) (cdr (assq x b))]
      [(list 'concat xs ...) (string-append* (map fe xs))]
      [(list 'to-text x) (number->string (fe x))]
      [(list 'pad-left-nontrunc x n p)
       (define str (fe x)) (define need (- (fe n) (string-length str)))
       (if (<= need 0) str (string-append (substring (string-append* (make-list (add1 need) (fe p))) 0 need) str))]
      [_ (refuse "formatter body ~s" e)])))

;; X1-OP only (never prep or replay): the tenant param has-issue-name-unique set, so the tenant has the
;; index K4 probes, UNIQUE issue(project_id, name) under name's collation (lang/shen/kx/inv/c7-facts.rktd).
;; A dtable keys no text column (q-interp: <col>__k is typed DDL's), so the loop applies the index as
;; PG would: an issue INSERT that leaves two rows equal on (project_id, coll-key(name)), neither NULL,
;; is a dup-key error (the identity draw kept, G2-39′).
(define name-index (make-parameter #f))
(define index-dups 0)
(define (name-index-check kd tb r db2 db1)
  (define (dup?)
    (define tbd (for/first ([t (dschema)] #:when (equal? (dtable-name t) "issue")) t))
    (define (pos c) (index-of (map dcol-name (dtable-cols tbd)) c))
    (define ks (for/list ([row (hash-ref db2 "issue" '())]
                          #:unless (or (eq? (list-ref row (pos "project_id")) 'null) (eq? (list-ref row (pos "name")) 'null)))
                 (cons (list-ref row (pos "project_id")) (key-of (list-ref row (pos "name"))))))
    (check-duplicates ks))
  (if (and (name-index) (eq? kd 'insert) (eq? tb 'issue) (eq? (car r) 'ok) (dup?))
      (begin (set! index-dups (add1 index-dups)) (values '(err dup-key) (keep-counters db2 db1)))
      (values r db2)))

;; ---------------------------------------------------------------- the run
;; a case: (list name dry fail lock inputs answers), fail = #f | (pipe STEP ERR) | (port X)
(struct st (env db stack lines events n) #:transparent)
(define (line! s fmt . a) (struct-copy st s [lines (cons (apply format fmt a) (st-lines s))]))
(define (event! s e) (struct-copy st s [events (cons e (st-events s))]))
(define (bind s x v) (struct-copy st s [env (cons (cons x v) (st-env s))]))

(define (run-case m c)
  (match-define (list* name dry fail lock inputs answers _) c)
  (define op-cs (cddr (md-op m)))
  (define (lookup s x)
    (define str (symbol->string x))
    (define parts (string-split str "." #:trim? #f))
    (define base (string->symbol (car parts)))
    (define v (cond [(assq base (st-env s)) => cdr] [else (refuse "unbound ~a" base)]))
    (for/fold ([v v]) ([f (cdr parts)])
      (match v
        [(cons 'rec fs) (cond [(assq (string->symbol f) fs) => cdr] [else (refuse "no field ~a" f)])]
        [_ (refuse "field ~a of a non-record" f)])))
  (define (enum-code t c)
    (match (hash-ref (md-types m) t (lambda () (refuse "no type ~a" t)))
      [(list 'enum _ ... (list 'cases cs ...)) (or (for/first ([x cs] #:when (eq? (car x) c)) (cadr x)) (refuse "no case ~a of ~a" c t))]
      [_ (refuse "~a is no enum" t)]))
  (define (ev s e)
    (match e
      [(? exact-integer? n) n]
      [(? string? x) x]
      ['true #t] ['false #f] ['unit 'unit]
      [(? symbol? x) (lookup s x)]
      [(list 'ctor 'none) 'null]
      [(list 'ctor 'some x) (ev s x)]
      [(list 'enum t c) (enum-code t c)]
      [(list 'record (list f x) ...) (cons 'rec (map (lambda (f x) (cons f (ev s x))) f x))]
      [(list 'and as ...) (for/and ([a as]) (truthy (ev s a)))]
      [(list 'or as ...) (for/or ([a as]) (truthy (ev s a)))]
      [(list 'not a) (not (truthy (ev s a)))]
      [(list 'if c a b) (if (truthy (ev s c)) (ev s a) (ev s b))]
      [(list 'some-is x k) (let ([v (ev s x)]) (and (exact-integer? v) (= v (ev s k))))]
      [(list 'get-or x d) (let ([v (ev s x)]) (if (eq? v 'null) (ev s d) v))]
      [(list 'blank? x) (equal? (strim (ev s x)) "")]
      [(list 'trim x) (let ([v (ev s x)]) (if (equal? (strim v) v) v (refuse "trim changes a value")))]
      [(list 'today-of x) (substring (ev s x) 0 10)]
      [(list (? symbol? f) args ...)
       (cond [(hash-ref (md-fns m) f #f) => (lambda (fn) (call-fn fn (map (lambda (a) (ev s a)) args)))]
             [(hash-ref (md-fmts m) f #f) => (lambda (fm) (call-fmt fm (map (lambda (a) (ev s a)) args)))]
             [else (refuse "no meaning for ~s" e)])]
      [_ (refuse "no meaning for ~s" e)]))
  (define (truthy v) (match v [#t #t] [#f #f] [_ (refuse "a guard value ~s" v)]))
  ;; defn: the clauses in order; options as none / (some P) (machine.shen sir.call)
  (define (call-fn fn vs)
    (match-define (list* 'fn f (list 'sig (list 'args ts ...) _) cls) fn)
    (define args (for/list ([v vs] [t ts]) (if (and (pair? t) (eq? (car t) 'option)) (if (eq? v 'null) '(none) (list 'some v)) v)))
    (let loop ([cls cls])
      (match cls
        ['() (refuse "~a: no clause matches" f)]
        [(cons (list 'clause (list 'pats ps ...) body more ...) rest)
         (define b (for/fold ([b '()]) ([p ps] [a args]) (and b (pat p a b))))
         (if b (fn-ev body b) (loop rest))])))
  (define (pat p a b)
    (match p
      ['_ b]
      [(? symbol? x) (cons (cons x a) b)]
      [(? exact-integer? n) (and (equal? a n) b)]
      [(list 'ctor 'none) (and (equal? a '(none)) b)]
      [(list 'ctor 'some q) (match a [(list 'some v) (pat q v b)] [_ #f])]
      [_ (refuse "defn pattern ~s" p)]))
  (define (fn-ev e b)
    (match e
      [(? exact-integer? n) n] ['true #t] ['false #f]
      [(? symbol? x) (cdr (or (assq x b) (refuse "defn unbound ~a" x)))]
      [(list 'add x y) (+ (fn-ev x b) (fn-ev y b))]
      [(list 'sub x y) (- (fn-ev x b) (fn-ev y b))]
      [_ (refuse "defn body ~s" e)]))
  (define (answer x) (cond [(assq x answers) => cadr] [else (refuse "no script answer for ~a" x)]))
  (define (port-fails? x) (equal? fail (list 'port x)))
  (define (port-of p) (or (hash-ref (md-ports m) p #f) (refuse "no port ~a" p)))
  (define (port-status p)
    (match (clause 'failure (cddr (port-of p))) [(list (list 'propagate n)) n] [_ (refuse "port ~a: failure policy not modelled" p)]))
  (define (suppressed? p) (equal? (clause 'dry-run (cddr (port-of p))) '(suppress)))
  ;; query: q-interp over the current database
  (define (query s q args)
    (define qf (hash-ref (md-queries m) q))
    (define ps (map car (or (clause 'params (cddr qf)) '())))
    (define j (hash-ref (qir) q (lambda () (refuse "no Q-IR twin of ~a" q))))
    (define pm (for/hash ([p (hash-ref j 'params)] [a args]) (values (car p) a)))
    (define rows (run-q-conc (hash-ref j 'spec) (st-db s) (qschema) pm))
    (define names (match (clause 'result (cddr qf)) [(list (list 'record (list f _ ...) ...)) f]))
    (unless (= (length ps) (length args)) (refuse "~a: arity" q))
    (for/list ([r rows]) (cons 'rec (map cons names r))))
  ;; ---- statements: -> (list 'go s) | (list 'end resp s) | (list 'cerr e args s) | (list 'serr s)
  (define (stmts ss s ctx)
    (match ss
      ['() (list 'go s)]
      [(cons x rest) (match (stmt x s ctx) [(list 'go s2) (stmts rest s2 ctx)] [r r])]))
  (define (or-arm more s ctx k)
    (match (clause 'or more) [#f (k)] [arm (stmts arm s ctx)]))
  (define (fail-with e args s ctx)
    (if (hash-ref ctx 'check #f) (list 'cerr e args s) (list 'end (list 'error e args) s)))
  (define (stmt x s ctx)
    (match x
      [(list 'let (? symbol? v) e) (list 'go (bind s v (ev s e)))]
      [(list 'seq ss ...) (stmts ss s ctx)]
      [(list 'let-port v p o a)
       (ev s a)
       (cond [(port-fails? v)
              (list 'end (list 'status (port-status p) 'unit) (event! (line! s "REQ port ~a ~a ~a -> failure" p o v) (list 'port p o v 'port-failure)))]
             [else (define r (answer v))
                   (list 'go (bind (event! (line! s "REQ port ~a ~a ~a -> ~a" p o v (show r)) (list 'port p o v 'ok)) v r))])]
      [(list 'read-one v q (list args ...) more ...)
       (define rows (query s q (map (lambda (a) (ev s a)) args)))
       (cond [(null? rows) (or-arm more (event! (line! s "REQ query ~a ~a -> none" q v) (list 'query q v 'none)) ctx
                                   (lambda () (refuse "read-one ~a: no row and no or-arm" v)))]
             [else (list 'go (bind (event! (line! s "REQ query ~a ~a -> row" q v) (list 'query q v 'row)) v (car rows)))])]
      [(list 'decode-vocab v _ label (list q args ...) more ...)
       (define l (ev s label))
       (define rows (query s q (map (lambda (a) (ev s a)) args)))
       (define hit (for/first ([r rows] #:when (text=? (cdr (cadr r)) l)) (cdr (caddr r))))
       (cond [hit (list 'go (bind (event! (line! s "REQ query ~a ~a -> row" q v) (list 'query q v 'row)) v hit))]
             [else (or-arm more (event! (line! s "REQ query ~a ~a -> none" q v) (list 'query q v 'none)) ctx
                           (lambda () (refuse "decode-vocab ~a: no or-arm" v)))])]
      [(list 'when c ss ...) (if (truthy (ev s c)) (scoped (stmts ss s ctx) s) (list 'go s))]
      [(list 'unless c ss ...) (if (truthy (ev s c)) (list 'go s) (scoped (stmts ss s ctx) s))]
      [(list 'if c a b) (scoped (stmt (if (truthy (ev s c)) a b) s ctx) s)]
      [(list 'tx cs ...)
       (define body (filter (lambda (y) (not (and (pair? y) (eq? (car y) 'on-env)))) cs))
       (define t (format "tx~a" (add1 (st-n s))))
       (define s1 (event! (line! (struct-copy st s [n (add1 (st-n s))] [stack (cons (cons t (st-db s)) (st-stack s))]) "REQ begin ~a" t)
                         (list 'begin)))
       (match (stmts body s1 ctx)
         [(list 'go s2)
          (define outer (cdr (st-stack s2)))
          (define rb? (and (= dry 1) (null? outer)))
          (define s3 (struct-copy st s2 [stack outer]
                                  [db (if rb? (keep-counters (st-db s2) (cdar (st-stack s2))) (st-db s2))]))
          (list 'go (event! (line! s3 "REQ ~a ~a" (if rb? "rollback" "commit") t) (list (if rb? 'rollback 'commit))))]
         [r r])]
      [(list 'lock v l k)
       (define key (ev s k))
       (list 'go (bind (event! (line! s "REQ lock ~a ~a ~a -> ~a" l v (show key) (show lock)) (list 'lock l v (list 'lock (if (eq? lock 'null) 'none lock)))) v lock))]
      [(list (and kd (or 'insert 'update-present)) v tb cls ...)
       (define stmt-q
         (match kd
           ['insert
            (match-define (list (list cs es) ...) (clause 'values cls))
            (list 'insert (symbol->string tb) (map symbol->string cs) (list (map (lambda (e) (ev s e)) es)))]
           ['update-present
            (list 'update (symbol->string tb) (list 'where (wpred s (car (clause 'where cls))))
                  (cons 'assign (for/list ([a (clause 'assign cls)]) (list (symbol->string (car a)) (dml-val (ev s (cadr a)))))))]))
       (define-values (r db2) (let-values ([(r0 d0) (q-dml Q-conc (dschema) (st-db s) stmt-q)]) (name-index-check kd tb r0 d0 (st-db s))))
       (define s2 (struct-copy st s [db db2]))
       (match r
         [(list 'ok a l)
          (list 'go (bind (event! (line! s2 "REQ dml ~a ~a ~a -> ok ~a ~a" kd tb v a (show l)) (list 'dml kd tb v 'ok))
                          v (list 'rec (cons 'affected a) (cons 'last-id l))))]
         [(cons 'err cls*)
          (define s3 (event! (line! s2 "REQ dml ~a ~a ~a -> err ~a" kd tb v (string-join (map symbol->string cls*) ",")) (list 'dml kd tb v 'sql-err)))
          (match (clause 'on cls)
            [(list (list 'sql-err _) arm ...) (stmts arm s3 ctx)]
            [#f (if (hash-ref ctx 'swallow #f) (list 'serr s3) (refuse "a DML error with no on-arm outside a swallow"))])])]
      [(list 'swallow cs ...)
       (define as (car (clause 'as cs)))
       (define defaults (for/list ([y cs] #:when (and (pair? y) (eq? (car y) 'default))) (cdr y)))
       (define body (filter (lambda (y) (not (and (pair? y) (memq (car y) '(as catches default))))) cs))
       (match (stmts body s (hash-set ctx 'swallow #t))
         [(list 'go s2) (list 'go (for/fold ([acc (struct-copy st s2 [env (st-env s)])]) ([d defaults])
                                    (bind acc (car d) (lookup s2 (car d)))))]
         [(list 'serr s2) (list 'go (for/fold ([acc (line! (struct-copy st s2 [env (st-env s)]) "SWALLOW ~a" as)]) ([d defaults])
                                      (bind acc (car d) (ev s (cadr d)))))]
         [r r])]
      [(list 'emit p o a (list 'phase ph))
       (ev s a)
       (if (and (= dry 1) (suppressed? p)) (list 'go s)
           (list 'go (event! (line! s "REQ emit ~a ~a ~a" p o ph) (list 'emit p o ph))))]
      [(list 'collect-errors v cs ...)
       (define checks (for/list ([y cs] #:when (and (pair? y) (eq? (car y) 'check))) (cddr y)))
       (define then (or (clause 'then cs) '()))
       (let loop ([cks checks] [s s] [errs '()])
         (match cks
           ['() (if (null? errs) (stmts then s ctx)
                    (list 'end (list 'errors (car (car (reverse errs))) (map cadr (reverse errs))) s))]
           [(cons ck rest)
            (match (stmts ck s (hash-set ctx 'check #t))
              [(list 'go s2) (loop rest s2 errs)]
              [(list 'cerr e args s2) (loop rest s2 (cons (list e args) errs))]
              [r r])]))]
      [(list 'fail e args ...) (fail-with e args s ctx)]
      [(list 'abort _ ...) (list 'end (list 'abort) s)]
      [(list 'respond n body _ ...) (list 'end (list 'status n (ev s body)) s)]
      [_ (refuse "no L3 meaning for the statement ~s" (if (pair? x) (car x) x))]))
  (define (scoped r s0)                     ; names bound in when/unless/if do not flow on (SW-2)
    (match r [(list 'go s2) (list 'go (struct-copy st s2 [env (st-env s0)]))] [_ r]))
  (define (dml-val v) (cond [(string? v) (list 'lit v)] [else v]))
  (define (wpred s p)
    (match p
      [(list (and o (or '= '< '<= '> '>=)) a b) (list (symbol->string o) (wpred s a) (wpred s b))]
      [(list 'col c) (symbol->string c)]
      [(list 'arg x) (let ([v (ev s x)]) (if (exact-integer? v) v (refuse "a non-integer WHERE argument")))]
      [_ (refuse "WHERE ~s" p)]))
  ;; ---- the pipeline, then the body
  (define pipeline (or (clause 'pipeline op-cs) '()))
  (define s0 (st (for/list ([i inputs]) (cons (car i) (cadr i))) (the-db0) '() '() '() 0))
  (define result
    (with-handlers ([refuse-exn? (lambda (e) (list 'refused (refuse-exn-msg e)))])
      (let pipe ([ps pipeline] [s s0])
        (match ps
          ['() (match (stmts (or (clause 'body op-cs) '()) s (hash))
                 [(list 'go s2) (refuse "the body ends with no response")]
                 [(list 'end r s2) (list r s2)]
                 [r (refuse "~a outside its construct" (car r))])]
          [(cons (list 'dry-run opts ...) rest)
           (if (and (= dry 1) (member '(outer-tx) opts))
               (pipe rest (event! (line! (struct-copy st s [stack (list (cons "dry" (st-db s)))]) "REQ begin dry") (list 'begin)))
               (pipe rest s))]
          [(cons (list step _ ...) rest)
           (match fail
             [(list 'pipe (== step) e) (list (list 'error e '()) (line! s "PIPE ~a -> ~a" step e))]
             [_ (pipe rest s)])]))))
  (match result
    [(list 'refused msg) (values (list (format "ERROR l3.refuse: ~a" msg)) '() #f)]
    [(list resp s)
     ;; a response closes every open transaction (rolled back), innermost first
     (define s2 (for/fold ([s s]) ([t (st-stack s)])
                  (line! (struct-copy st s [db (keep-counters (st-db s) (cdr t))]) "REQ rollback ~a" (car t))))
     (define s3 (struct-copy st s2 [stack '()]))
     (define rl (match resp
                  [(list 'status n v) (format "RESP status ~a ~a" n (show v))]
                  [(list 'error e args) (format "RESP error ~a~a" e (string-append* (for/list ([a args]) (string-append " " (sir->string a)))))]
                  [(list 'errors e argss) (format "RESP error ~a~a" e (string-append* (for/list ([as argss]) (string-append " |" (string-append* (for/list ([a as]) (string-append " " (sir->string a))))))))]
                  [(list 'abort) "RESP abort"]))
     ;; X3 (G2S-08′): the invariants about this variant's op, read by inv-x1's claim-holds over this run
     (define x3
       (if (x3-about)
           (let ([v (concrete-view m resp s (st-db s3) (reverse (st-events s)) enum-code call-fmt)])
             (for/list ([inv (x3-invariants (md-forms m) (x3-about))]) (x3-line inv v)))
           '()))
     (values (append (reverse (st-lines s3)) (list rl) (dump (st-db s3)) x3 (list "END"))
             (reverse (cons (list 'respond resp) (st-events s)))
             (list resp (st-db s3)))]))

;; the database with the identity counters of `from` kept (a rollback keeps the draw, G2-39′)
;; the concrete claim view of one run (G2S-08′ X3): the op's final locals, the pre (seed) and post rows,
;; text equality under the fixture collation's codec key, the response, the reached statements
(define (concrete-view m resp s post events enum-code call-fmt)
  (define errs (for/hash ([f (md-forms m)] #:when (and (pair? f) (eq? (car f) 'http-error))) (values (cadr f) (car (clause 'status (cddr f))))))
  (define-values (status etag)
    (match resp
      [(list 'status n _) (values n 'none)]
      [(list 'error e _) (values (hash-ref errs e) e)]
      [(list 'errors e _) (values (hash-ref errs e) e)]
      [(list 'abort) (values 0 'none)]))
  (define (lookup x)
    (define parts (string-split (symbol->string x) "." #:trim? #f))
    (define v (cond [(assq (string->symbol (car parts)) (st-env s)) => cdr] [else (refuse "unbound ~a" x)]))
    (for/fold ([v v]) ([f (cdr parts)])
      (match v [(cons 'rec fs) (cond [(assq (string->symbol f) fs) => cdr] [else (refuse "no field ~a" f)])] [_ (refuse "field of a non-record ~a" x)])))
  (define (rows t which)
    (define tb (or (for/first ([tb (dschema)] #:when (equal? (dtable-name tb) (symbol->string t))) tb) (refuse "no table ~a" t)))
    (define names (for/list ([c (dtable-cols tb)]) (string->symbol (dcol-name c))))
    (for/list ([r (hash-ref (if (eq? which 'pre) (the-db0) post) (dtable-name tb) '())]) (cons #t (map cons names r))))
  (cview lookup rows
         (lambda (t c a b) (if (and (string? a) (string? b)) (text=? a b) (equal? a b)))
         (lambda (f vs) (call-fmt (hash-ref (md-fmts m) f) vs))
         (lambda (str) str)
         status (lambda (e) (equal? e etag))
         (lambda (k) (for/or ([e events])
                       (match* (k e)
                         [((cons kd v) (list 'dml kd2 _ v2 _)) (and (eq? kd kd2) (eq? v v2))]
                         [((cons 'emit p) (list 'emit p2 _ _)) (eq? p p2)]
                         [(_ _) #f])))
         (lambda (p) #f) (lambda (p) (and (memq p (x3-tparams)) #t))
         (md-types m)
         (for/hash ([f (md-forms m)] #:when (and (pair? f) (eq? (car f) 'qfn))) (values (cadr f) f))
         enum-code))
(define (keep-counters from db)
  (for/fold ([d db]) ([(k v) (in-hash from)] #:when (pair? k)) (hash-set d k v)))
(define (dump db)
  (append
   (for*/list ([tb (dschema)] [r (hash-ref db (dtable-name tb) '())])
     (format "ROW ~a ~a" (dtable-name tb) (string-join (map show r) "|")))
   (for/list ([tb (dschema)] #:when (hash-has-key? db (cons 'identity (dtable-name tb))))
     (format "COUNTER ~a ~a" (dtable-name tb) (hash-ref db (cons 'identity (dtable-name tb)))))))

;; ---------------------------------------------------------------- the op-machine walk
(define (u x) (string-replace (format "~a" x) "-" "_"))
(define (walk-machine m-forms events dry)
  (define d (collect-decls m-forms))
  (define op (for/first ([f m-forms] #:when (and (pair? f) (eq? (car f) 'op))) f))
  (define mach (op-elab d op))
  (define nodes (machine-nodes mach))
  (define (closure pcs)
    (let loop ([todo pcs] [seen '()])
      (match todo
        ['() seen]
        [(cons pc rest)
         (if (memv pc seen) (loop rest seen)
             (let ([n (hash-ref nodes pc)])
               (match (node-kind n)
                 ['branch (loop (append (map cdr (node-edges n)) rest) (cons pc seen))]
                 ['split (loop (cons (cdr (assv dry (node-edges n))) rest) (cons pc seen))]
                 [_ (loop rest (cons pc seen))])))])))
  (define (resp-of n key) (for/first ([e (node-edges n)] #:when (equal? (car e) key)) (cdr e)))
  (define (matches n ev)
    (define r (node-req n))
    (match* (ev r)
      [((list 'query q x resp) (list 'Query q2 x2)) (and (eq? q q2) (eq? x x2) (resp-of n resp))]
      [((list 'dml kd tb x resp) (list 'Dml kd2 tb2 x2)) (and (eq? kd kd2) (eq? tb tb2) (eq? x x2) (resp-of n resp))]
      [((list 'port p o x resp) (list 'Port p2 o2 x2)) (and (equal? (u p) p2) (equal? (u o) o2) (eq? x x2) (resp-of n resp))]
      [((list 'emit p o ph) (list 'Port p2 o2 #f))
       (and (equal? (u p) p2) (equal? (u o) o2)
            (member (list 'emit (u p) (u o) (u ph)) (node-tokens n))
            (resp-of n 'ok))]
      [((list 'lock l x resp) (list 'Lock l2 x2)) (and (eq? l l2) (eq? x x2) (resp-of n resp))]
      [((list 'begin) (list 'Begin _)) (resp-of n 'ok)]
      [((list 'commit) (list 'Commit _)) (resp-of n 'ok)]
      [((list 'rollback) (list 'Rollback _)) (resp-of n 'ok)]
      [((list 'respond resp) (list 'Respond r2))
       (and (match* (resp r2)
              [((list 'status s _) (list 'status s2)) (= s s2)]
              [((list 'error e _) (list 'error e2)) (eq? e e2)]
              [((list 'errors e _) (list 'error e2)) (eq? e e2)]
              [((list 'abort) (list 'abort)) #t]
              [(_ _) #f])
            'end)]
      [(_ _) #f]))
  (let loop ([evs events] [pcs (list (machine-entry mach))] [i 0])
    (match evs
      ['() (if (equal? pcs '(end)) #f "the trace ends before a response")]
      [(cons ev rest)
       (define next (remove-duplicates
                     (for*/list ([pc (closure (filter number? pcs))]
                                 [n (in-value (hash-ref nodes pc))]
                                 #:when (eq? (node-kind n) 'req)
                                 [t (in-value (matches n ev))] #:when t)
                       t)))
       (if (null? next) (format "event ~a ~s is no req node of the machine reachable here" i ev)
           (loop rest next (add1 i)))])))

;; ---------------------------------------------------------------- cases
(define/lazy (base) (hash-ref (fixture) 'base))
(define (jval v) (if (eq? v 'null) 'null v))
(define/lazy (base-inputs) (for/list ([(k v) (in-hash (hash-ref (base) 'inputs))]) (list k (jval v))))
(define/lazy (base-answers) (for/list ([(k v) (in-hash (hash-ref (base) 'answers))]) (list k (jval v))))
(define (sorted kvs) (sort kvs symbol<? #:key car))
(define (with kvs k v) (sorted (cons (list k v) (filter (lambda (x) (not (eq? (car x) k))) kvs))))
(define (mk name dry fail lock inputs answers) (list name dry fail lock (sorted inputs) (sorted answers)))
(define flag-names '(fa fb wh im show))
(define (sweep)
  (for*/list ([bits (in-range 32)] [dry '(0 1)]
              [vals (in-value (for/list ([f flag-names] [i (in-naturals)]) (list f (bitwise-bit-set? bits i))))]
              [gate (in-value (or (cadr (assq 'fa vals)) (cadr (assq 'fb vals))))]
              [lock (if gate '(1 0 null) '(1))])
    (mk (format "v~a-d~a-l~a" (string-join (for/list ([v vals]) (if (cadr v) "1" "0")) "") dry lock) dry #f lock
        (base-inputs) (for/fold ([a (base-answers)]) ([v vals]) (with a (car v) (cadr v))))))
(define (extras)
  (define (in k v) (with (base-inputs) k v))
  (define (ans k v) (with (base-answers) k v))
  (append*
   (for/list ([dry '(0 1)])
     (define (x name fail inputs answers [lock 1]) (mk (format "~a-d~a" name dry) dry fail lock inputs answers))
     (list (x "pipe-auth" '(pipe authenticate unauthorized) (base-inputs) (base-answers))
           (x "pipe-perm-missing" '(pipe permission not-found-mw) (base-inputs) (base-answers))
           (x "pipe-perm-forbidden" '(pipe permission forbidden-project) (base-inputs) (base-answers))
           (x "pipe-rate" '(pipe rate-limit rate-limited) (base-inputs) (base-answers))
           (x "pipe-scope" '(pipe scope insufficient-scope) (base-inputs) (base-answers))
           (x "port-auth" '(port actor) (base-inputs) (base-answers))
           (x "port-fa" '(port fa) (base-inputs) (base-answers))
           (x "port-wh" '(port wh) (base-inputs) (base-answers))
           (x "no-project" #f (in 'project_id 99) (base-answers))
           (x "no-desc" #f (in 'description 'null) (base-answers))
           (x "status-draft" #f (in 'status "Draft") (base-answers))
           (x "status-unknown" #f (in 'status "Banana") (base-answers))
           (x "priority-unknown" #f (in 'priority "Banana") (base-answers))
           (x "all-invalid" #f (with (with (in 'description 'null) 'status "Banana") 'priority "Banana") (base-answers))
           (x "desc-too-long" #f (in 'description (make-string 8192 #\d)) (base-answers))
           (x "project-20-wh" #f (with (in 'project_id 20) 'priority "Low") (ans 'wh #t))
           (x "project-10-wh-ll" #f (base-inputs) (with (ans 'wh #t) 'im #t))
           (x "lock-busy-wh" #f (base-inputs) (with (ans 'fa #t) 'wh #t) 0)
           ;; the follower insert hits the seeded (7, 9) row: dup-key, caught by its swallow
           (x "follow-dup-wh" #f (base-inputs) (with (ans 'actor 9) 'wh #t))
           (x "follow-dup-lock-null" #f (base-inputs) (with (with (ans 'actor 9) 'fb #t) 'show #f) 'null)))))
(define (l3-cases) (append (sweep) (extras)))

;; ---------------------------------------------------------------- trace translation (fg-f4 traces)
(define known-flags '(("multi-equipment-issues" . fa) ("sdlcd-2889-renumber-observations" . fb) ("api-v3-webhook-delivery" . wh)))
(define body-fields '("description" "status" "priority" "lessons_learned"))
(define (trace-cases vendored)
  (define j (call-with-input-file vendored read-json))
  (define skips '()) (define live '())
  (for ([t (hash-ref j 'traces)])
    (define id (hash-ref t 'id))
    (define (skip! r) (set! skips (cons (list id r) skips)))
    (define req (hash-ref t 'request))
    (define body (hash-ref req 'body))
    (define hdrs (hash-ref req 'headers))
    (define (hdr k) (for/first ([(h v) (in-hash hdrs)] #:when (string-ci=? (symbol->string h) k)) v))
    (define flags (hash-ref t 'flags))
    (define hold (hash-ref t 'hold_lock 'null))
    (cond
      [(not (regexp-match? #px"^/api/v3/project/70301/issues$" (hash-ref req 'path))) (skip! "project or route not in the synthetic fixture (project 10 stands for 70301)")]
      [(not (hash? body)) (skip! "no JSON object body (the request codec, G2-30a)")]
      [(for/or ([k (hash-keys body)]) (and (regexp-match? #rx"^[$]" (symbol->string k)) k)) (skip! "a raw or form-encoded body (the request codec, G2-30a)")]
      [(for/first ([k (hash-keys body)] #:unless (member (symbol->string k) body-fields)) k)
       => (lambda (k) (skip! (format "body field ~a is not an input of the synthetic module" k)))]
      [(for/first ([v (hash-values body)] #:unless (or (string? v) (eq? v 'null))) v)
       => (lambda (v) (skip! "a non-string body value (the request codec, G2-30a)"))]
      [(for/first ([v (hash-values body)] #:when (and (string? v) (for/or ([c v]) (> (char->integer c) #xFFFF)))) v)
       => (lambda (v) (skip! "a 4-byte UTF-8 value: the synthetic module declares utf8mb4 (the as-is table is utf8mb3)"))]
      [(for/first ([(k v) (in-hash flags)] #:unless (assoc (symbol->string k) known-flags)) k)
       => (lambda (k) (skip! (format "flag or environment key ~a is not a port of the synthetic module" k)))]
      [(not (hdr "Authorization")) (skip! "no credential: the authenticate step's outcome is the pipeline actor's (G1), not scripted from a trace")]
      [(not (member (hash-ref t 'token 'null) '("all-explicit"))) (skip! "a token other than all-explicit: its scope / permission outcome is fg-f4's fixture world")]
      [(and (hdr "X-FG-Dry-Run") (not (equal? (hdr "X-FG-Dry-Run") "true"))) (skip! "a dry-run header value other than true (header decoding is the codec's, G2-30a)")]
      [(and (hash? hold) (not (equal? (hash-ref (hash-ref hold 'spec) 'kind) "get_lock"))) (skip! "a row lock held by another session (an env outcome, not scripted)")]
      [else
       (define (bv k) (let ([v (hash-ref body (string->symbol k) 'null)]) (if (string? v) (let ([x (strim v)]) (if (equal? x "") 'null x)) 'null)))
       (define pr (bv "priority"))
       (define inputs
         (sorted (list (list 'project_id 10) (list 'description (bv "description")) (list 'status (bv "status"))
                       ;; the default ladder, step (1): Low when the project lists it (codec-rule
                       ;; priority-default-ladder; fg-f4 v3-issues-common.g2s.shen:254). Translator assumption.
                       (list 'priority (if (eq? pr 'null) "Low" pr))
                       (list 'lessons_learned (bv "lessons_learned")))))
       (define answers
         (for/fold ([a (base-answers)]) ([(k v) (in-hash flags)])
           (with a (cdr (assoc (symbol->string k) known-flags)) (and v #t))))
       (define tables (sort (for/list ([k (hash-ref t 'db_tables)]) (regexp-replace #rx"^fg_tenant[.]" k "")) string<?))
       (set! live (cons (list (mk (string-append "trace:" id) (if (hdr "X-FG-Dry-Run") 1 0) #f (if (hash? hold) 0 1) inputs answers)
                              (hash-ref t 'status) tables)
                        live))]))
  (values (reverse live) (reverse skips) (hash-ref j 'source_sha256) (hash-ref j 'aurora_equivalent)))

;; ---------------------------------------------------------------- Shen data
(define (sym x) (if (symbol? x) (symbol->string x) x))
(define (shen-val v)
  (cond [(eq? v 'null) "null"] [(eq? v #t) "true"] [(eq? v #f) "false"]
        [(exact-integer? v) (shen-int v)]
        [(string? v) (text-val v (list (coll)))]
        [else (error 'l3-loop "unsupported value ~s" v)]))
(define (shen-case c)
  (match-define (list* name dry fail lock inputs answers db) c)
  (apply sl (format "~s" name) (number->string dry)
         (match fail [#f "none"] [(list 'pipe st e) (sl "pipe" (sym st) (sym e))] [(list 'port x) (sl "port" (sym x))])
         (shen-val lock)
         (sl* (for/list ([i inputs]) (sl (sym (car i)) (shen-val (cadr i)))))
         (sl* (for/list ([a answers]) (sl (sym (car a)) (shen-val (cadr a)))))
         (if (pair? db) (list (db-shen (car db))) '())))
;; a seeded database [Tables Counters] as Shen data
(define (db-shen db)
  (sl (sl* (for/list ([tb (dschema)])
             (sl* (cons (dtable-name tb) (for/list ([r (hash-ref db (dtable-name tb) '())]) (sl* (map shen-val r)))))))
      (sl* (for/list ([tb (dschema)] #:when (hash-has-key? db (cons 'identity (dtable-name tb))))
             (format "[~a | ~a]" (dtable-name tb) (shen-int (hash-ref db (cons 'identity (dtable-name tb)))))))))
(define (dtype-shen t)
  (match t
    [(list 'int b u) (sl "int" (number->string b) (if u "true" "false"))]
    [(list 'text kind n) (sl "text" kind (if n (number->string n) "0"))]
    [(list 'date) (sl "date")]
    [(list 'bool) (sl "bool")]
    [_ (error 'l3-loop "dschema type ~s" t)]))
(define (data-text cases literals [computed '()])
  (string-join
   (list
    (format "(set l2.schema [])")
    (format "(set l2.dschema ~a)"
            (sl* (for/list ([tb (dschema)])
                   (sl (dtable-name tb)
                       (sl* (for/list ([c (dtable-cols tb)])
                              (sl (dcol-name c) (dtype-shen (dcol-type c)) (if (dcol-nullable?* c) "true" "false") "utf8mb4")))
                       (sl* (dtable-primary* tb))
                       (sl* (for/list ([uq (dtable-uniques* tb)]) (sl* (cons (car uq) (cdr uq)))))
                       (sl* (for/list ([f (dtable-fks* tb)]) (sl (car f) (sl* (cadr f)) (caddr f) (sl* (cadddr f)))))
                       (sl* (for/list ([d (dtable-defaults* tb)]) (sl (car d) "identity")))))))
    (format "(set l3.db0 ~a)" (db-shen (db0)))
    (format "(set l3.x3-about ~a)" (if (x3-about) (form->shen (x3-about)) "none"))
    (format "(set l3.x3-tparams ~a)" (sl* (map symbol->string (x3-tparams))))
    ;; the codec keys of the texts the op computes (formatter outputs): Shen computes no collation key
    ;; (G2S-DESIGN §3), so inv.shen's claim reading keys such a text from this table
    (format "(set l3.text-keys ~a)" (sl* (for/list ([s computed]) (shen-val s))))
    (format "(set l3.literals ~a)" (sl* (for/list ([s literals]) (sl (format "~s" s) (shen-val s)))))
    (format "(set l3.cases ~a)" (sl* (map shen-case cases))))
   "\n"))
(require (only-in "../q-interp.rkt" [dcol-nullable? dcol-nullable?*] [dtable-primary dtable-primary*]
                  [dtable-uniques dtable-uniques*] [dtable-fks dtable-fks*] [dtable-defaults dtable-defaults*]))
(define (string-literals x)
  (cond [(string? x) (list x)] [(pair? x) (append-map string-literals x)] [else '()]))

;; ---------------------------------------------------------------- prep
(define (prep out label)
  (define-values (variant tps) (match label ["as-is+name-index" (values "as-is" '(has-issue-name-unique))] [v (values v '())]))
  (parameterize ([x3-about (variant-about variant)] [x3-tparams tps]) (prep* out variant label)))
(define (prep* out variant label)
  (make-directory* out)
  (define text (variant-text variant))
  (define m (load-module text))
  (define-values (traces skips src-sha aurora) (trace-cases (build-path l3dir "issues-post.json")))
  (define cases (append (l3-cases) (if (equal? variant "as-is") (map car traces) '())))
  (with-output-to-file (build-path out "l3.g2s.shen") #:exists 'truncate (lambda () (write-string text)))
  (define fmts (box '()))
  (define bad '())
  (define outcomes (make-hash))
  (define all-lines
    (append*
     (for/list ([c cases] [i (in-naturals)])
       (define-values (lines events out) (parameterize ([case-db0 (and (= (length c) 7) (list-ref c 6))] [fmt-outputs fmts]) (run-case m c)))
       (hash-set! outcomes (car c) out)
       (when (pair? events)
         (define w (walk-machine (md-forms m) events (cadr c)))
         (when w (set! bad (cons (format "case ~a ~a: ~a" i (car c) w) bad))))
       (when (null? events) (set! bad (cons (format "case ~a ~a: ~a" i (car c) (car lines)) bad)))
       (for/list ([l lines]) (format "~a ~a" i l)))))
  (with-output-to-file (build-path out "l3.data.shen") #:exists 'truncate
    (lambda () (write-string (data-text cases (remove-duplicates (string-literals (md-op m))) (sort (remove-duplicates (unbox fmts)) string<?))) (newline)))
  (with-output-to-file (build-path out "l3.expected") #:exists 'truncate (lambda () (for ([l all-lines]) (displayln l))))
  (with-output-to-file (build-path out "l3.names") #:exists 'truncate (lambda () (for ([c cases]) (printf "~a ~a\n" (car c) (cadr c)))))
  (printf "L3-CORPUS variant=~a cases=~a module-sha256=~a\n" label (length cases) (sha256-hex (string->bytes/utf-8 text)))
  (when (equal? label "as-is")
    (printf "L3-TRACES source-sha256=~a aurora_equivalent=~a replayed=~a skipped=~a\n" src-sha aurora (length traces) (length skips))
    ;; recorded vs replayed: the status, and the tables the request wrote among issue and webhook_events
    ;; (issue_followers is the module's synthetic LOST-2 write, not C7 PHP's; the trace's diff scope)
    (define errs (for/hash ([f (md-forms m)] #:when (and (pair? f) (eq? (car f) 'http-error))) (values (cadr f) (car (clause 'status (cddr f))))))
    (define watched '("issue" "webhook_events"))
    (for ([t traces])
      (define o (hash-ref outcomes (car (car t)) #f))
      (define got-status (match o [(list (list 'status n _) _) n] [(list (list (or 'error 'errors) e _) _) (hash-ref errs e)] [_ "none"]))
      (define got-tables (if o (for/list ([tb watched] #:unless (equal? (hash-ref (cadr o) tb '()) (hash-ref (db0) tb '()))) tb) '()))
      (printf "L3-TRACE ~a status=~a tables=~a replayed-status=~a replayed-tables=~a\n" (car (car t)) (cadr t)
              (string-join (filter (lambda (x) (member x watched)) (caddr t)) ",") got-status (string-join got-tables ",")))
    (for ([s skips]) (printf "L3-SKIP ~a ~a\n" (car s) (cadr s))))
  ;; op-elab's own judgments on the variant module (check-protocol with EM-01/EM-07, the slot link,
  ;; sql-snapshot, err-cooccur): the machine the walk uses must be one op-elab accepts
  (printf "L3-CHECK ~a ~a\n" label
          (with-handlers ([exn:diagnostic? (lambda (e) (let ([p (exn:diagnostic-payload e)]) (format "reject ~a ~a" (hash-ref p 'rule) (hash-ref p 'reason))))])
            (op-check-forms (md-forms m)) "pass"))
  ;; every token program op-elab elaborates, through check-protocol: how many put a post-commit emit
  ;; where no outermost commit precedes it (EM-01, EL-3's symptom); 0 on an accepted module
  (define ports (hash-ref (sir->ports (md-forms m)) 'ports))
  (define progs (append-map cdr (op-programs-forms (md-forms m))))
  (define em01
    (for/sum ([p progs])
      (with-handlers ([exn:diagnostic? (lambda (e) (if (regexp-match? #rx"post_commit: not after an outermost commit" (hash-ref (exn:diagnostic-payload e) 'reason "")) 1 0))])
        (check-protocol (for/list ([t p] #:unless (memq (car t) '(sql-snapshot lock)))
                          (match t [(list 'emit p o ph) (list "emit" p o ph)] [(list a x) (list (symbol->string a) x)]))
                        ports)
        0)))
  (printf "L3-PROTOCOL ~a programs=~a em01=~a\n" label (length progs) em01)
  (cond [(null? bad) (printf "L3-MACHINE ok=~a\n" (length cases))]
        [else (for ([b (reverse bad)]) (printf "L3-MACHINE MISMATCH ~a\n" b)) (exit 1)]))
(define (sha256-hex bs) (bytes->hex-string (sha256-bytes bs)))

;; ---------------------------------------------------------------- replay (G2S-08′, §4.4 item 3)
;; Each witness model inv-x1 decoded (the as-is entries of OBLIGATIONS.json, tenant -) becomes one L3
;; case with its own seeded database: integer, boolean and NULL values as the model has them; a text
;; value is the string literal the model gives the same encoding, else "t<encoding>" (so equal
;; encodings stay equal strings, and the model's replay constraints made every key comparison of the
;; run raw); the clock answer is a fixed instant (only today-of reads it). Writes OUTDIR as prep does,
;; with the as-is module and X3 about the as-is op, and prints "REPLAY-CASE <case> <invariant> <hole>".
(define (replay out obligations)
  (make-directory* out)
  (define text (variant-text "as-is"))
  (define m (load-module text))
  (define j (call-with-input-file obligations read-json))
  (define cases
    (for*/list ([e (hash-ref j 'obligations)]
                #:when (and (equal? (hash-ref e 'kind #f) "as-is") (equal? (hash-ref e 'tenant #f) "-")
                            (equal? (hash-ref e 'variant #f) "as-is"))
                [w (hash-ref e 'witnesses '())]
                #:when (hash? (hash-ref w 'model #f)))
      (model-case (format "replay-~a-~a" (hash-ref e 'id) (hash-ref w 'hole)) (hash-ref w 'model) m)))
  (parameterize ([x3-about (variant-about "as-is")])
    (with-output-to-file (build-path out "l3.g2s.shen") #:exists 'truncate (lambda () (write-string text)))
    (with-output-to-file (build-path out "l3.data.shen") #:exists 'truncate
      (lambda () (write-string (data-text cases (remove-duplicates (string-literals (md-op m))))) (newline)))
    (define lines
      (append*
       (for/list ([c cases] [i (in-naturals)])
         (define-values (ls _ev _o) (parameterize ([case-db0 (list-ref c 6)]) (run-case m c)))
         (for/list ([l ls]) (format "~a ~a" i l)))))
    (with-output-to-file (build-path out "l3.expected") #:exists 'truncate (lambda () (for ([l lines]) (displayln l))))
    (with-output-to-file (build-path out "l3.names") #:exists 'truncate (lambda () (for ([c cases]) (printf "~a ~a\n" (car c) (cadr c))))))
  (for ([c cases]) (printf "REPLAY-CASE ~a\n" (car c)))
  (printf "REPLAY-CORPUS cases=~a module-sha256=~a\n" (length cases) (sha256-hex (string->bytes/utf-8 text))))
(define (model-case name model m)
  (define lits (for/hash ([(k v) (in-hash (hash-ref model 'lits))]) (values v (symbol->string k))))
  (define (txt v) (cond [(eq? v 'null) 'null] [(hash-ref lits v #f)] [else (format "t~a" v)]))
  (define vars (hash-ref model 'vars))
  (define (var x) (let ([kv (hash-ref vars x (lambda () (refuse "replay: the model has no ~a" x)))])
                    (match kv
                      [(list "text" v) (txt v)]
                      [(list "instant" _) "2026-01-01T00:00:00Z"]
                      [(list "lock" (list n v)) (if (eq? n #t) 'null v)]
                      [(list _ v) v])))
  (define pre (hash-ref model 'pre))
  (define db
    (q-identity-sync
     (dschema)
     (for/hash ([tb (dschema)])
       (values (dtable-name tb)
               (for/list ([r (hash-ref pre (string->symbol (dtable-name tb)) '())])
                 (for/list ([c (dtable-cols tb)] [v r])
                   (if (memq (car (dcol-type c)) '(text date)) (txt v) v)))))))
  (define inputs (for/list ([x '(project_id description status priority lessons_learned)]) (list x (var x))))
  (define answers (for/list ([x (map car (base-answers))]) (list x (var x))))
  (list name (if (eq? (var 'dry) #t) 1 0) #f (var 'got) (sorted inputs) (sorted answers) db))

;; ---------------------------------------------------------------- X1-OP (G2S-08′ review)
;; inv-x1's op semantics (sym-run / run-op, the code every X1 verdict rests on) against this loop:
;; every case prep runs, its draws pinned in run-op (inv-x1 x1-op-check), its outcome compared with
;; the loop's: status, error tag, post rows, counters, the DML statements reached, the ports emitted.
;; Prints "X1-OP <variant> <i> <case> equal|DIFFERENT <what>" per case and "X1-OP-CORPUS ...".
;; The text functions and a text cell's write error are the loop's: trim / blank? / today-of as `ev`
;; reads them, the formatters by call-fmt, the write error by q-dml's text rule (varchar(n): longer
;; than n unless the rest is spaces, utf8mb3 above U+FFFF; date: YYYY-MM-DD, a Gregorian date).
(define (ymd-ok? s)
  (match (regexp-match #px"^([0-9]{4})-([0-9]{2})-([0-9]{2})$" s)
    [(list _ y mo d)
     (define-values (yy mm dd) (values (string->number y) (string->number mo) (string->number d)))
     (define leap (and (zero? (modulo yy 4)) (or (not (zero? (modulo yy 100))) (zero? (modulo yy 400)))))
     (and (>= yy 1) (<= 1 mm 12) (<= 1 dd (list-ref (list 31 (if leap 29 28) 31 30 31 30 31 31 30 31 30 31) (sub1 mm))))]
    [_ #f]))
(define (text-write-err? t c s)
  (define tb (or (for/first ([tb (dschema)] #:when (equal? (dtable-name tb) t)) tb) (refuse "x1-op: no table ~a" t)))
  (define col (or (for/first ([d (dtable-cols tb)] #:when (equal? (dcol-name d) c)) d) (refuse "x1-op: no column ~a.~a" t c)))
  (match (dcol-type col)
    [(list 'text kind n)
     (or (and (equal? kind "varchar") (> (string-length s) n) (not (regexp-match? #px"^ *$" (substring s n))))
         (and (equal? (dcol-charset col) "utf8mb3") (for/or ([ch (in-string s)]) (> (char->integer ch) #xFFFF))))]
    [(list 'date) (not (ymd-ok? s))]
    [ty (refuse "x1-op: a text write to ~a.~a of type ~s" t c ty)]))
(define (x1-op variant [tparam #f])
  (define text (variant-text variant))
  (define m (load-module text))
  (define-values (traces _skips _sha _aurora) (trace-cases (build-path l3dir "issues-post.json")))
  (define cases (append (l3-cases) (if (equal? variant "as-is") (map car traces) '())))
  (define bs (file->bytes c7-path))
  (define keys (hash-ref (fixture) 'keys))
  (define facts (call-with-input-file (R "lang" "shen" "kx" "inv" "c7-facts.rktd") read))
  (define errs (for/hash ([f (md-forms m)] #:when (and (pair? f) (eq? (car f) 'http-error))) (values (cadr f) (car (clause 'status (cddr f))))))
  (define procs (hasheq 'trim strim 'blank? (lambda (s) (equal? (strim s) "")) 'today-of (lambda (s) (substring s 0 10))
                        'fmt (lambda (f vs) (call-fmt (hash-ref (md-fmts m) f) vs)) 'text-err text-write-err?))
  (define label (if tparam (string-append variant "+name-index") variant))
  (define (split db) (values (for/hash ([(k v) (in-hash db)] #:when (string? k)) (values k v))
                             (for/hash ([(k v) (in-hash db)] #:when (pair? k)) (values (cdr k) v))))
  (define n-equal
    (for/sum ([c cases] [i (in-naturals)])
      (match-define (list* name dry fail lock inputs answers _) c)
      (define own (and (= (length c) 7) (list-ref c 6)))
      (define-values (lines events out) (parameterize ([case-db0 own] [name-index tparam]) (run-case m c)))
      (define-values (db0 ctr0) (split (parameterize ([case-db0 own]) (the-db0))))
      (define verdict
        (match out
          [(list resp post)
           (define-values (post-rows post-ctr) (split post))
           (define-values (status etag)
             (match resp
               [(list 'status n _) (values n 'none)]
               [(list (or 'error 'errors) e _) (values (hash-ref errs e) e)]
               [(list 'abort) (values 0 'none)]))
           (x1-op-check bs variant keys facts
                        (hasheq 'dry dry 'fail fail 'lock lock 'inputs inputs 'answers answers 'db db0 'counters ctr0 'tparam tparam)
                        (hasheq 'status status 'etag etag 'post post-rows 'counters post-ctr
                                'dml (for/list ([e events] #:when (eq? (car e) 'dml)) (cons (list-ref e 1) (list-ref e 3)))
                                'emits (remove-duplicates (for/list ([e events] #:when (eq? (car e) 'emit)) (list-ref e 1))))
                        procs)]
          [_ (list 'DIFFERENT (format "the loop refused: ~a" (car lines)))]))
      (printf "X1-OP ~a ~a ~a ~a\n" label i name (string-join (map (lambda (x) (format "~a" x)) verdict) " "))
      (if (equal? verdict '(equal)) 1 0)))
  (printf "X1-OP-CORPUS variant=~a cases=~a equal=~a~a\n" label (length cases) n-equal
          (if tparam (format " index-dup-key=~a" index-dups) "")))

;; ---------------------------------------------------------------- vendor
(define (vendor issues manifest out)
  (define bs (file->bytes issues))
  (define m (call-with-input-file manifest read-json))
  (define mi (hash-ref (hash-ref m 'traces) 'issues))
  (define sha (sha256-hex bs))
  (unless (equal? sha (hash-ref mi 'sha256)) (error 'l3-loop "issues.jsonl sha256 ~a is not the manifest's ~a" sha (hash-ref mi 'sha256)))
  (define traces
    (for/list ([l (in-lines (open-input-bytes bs))]
               #:when (> (string-length l) 0)
               [t (in-value (with-input-from-string l read-json))]
               #:when (and (equal? (hash-ref (hash-ref t 'request) 'method) "POST")
                           (regexp-match? #px"^/api/v3/project/[0-9]+/issues$" (hash-ref (hash-ref t 'request) 'path))))
      (define req (hash-ref t 'request))
      (hasheq 'id (hash-ref t 'id) 'token (hash-ref t 'token) 'flags (hash-ref t 'flags)
              'request (hasheq 'path (hash-ref req 'path) 'body (hash-ref req 'body)
                               'headers (for/hasheq ([(k v) (in-hash (hash-ref req 'headers))])
                                          (values k (if (string-ci=? (symbol->string k) "authorization") "<credential>" v))))
              'hold_lock (let ([h (hash-ref t 'hold_lock 'null)]) (if (hash? h) (hasheq 'spec (hasheq 'kind (hash-ref (hash-ref h 'spec) 'kind))) 'null))
              'status (hash-ref (hash-ref t 'response) 'status)
              'db_tables (let ([d (hash-ref t 'db)]) (if (hash? d) (sort (map symbol->string (hash-keys d)) string<?) '())))))
  (call-with-output-file out #:exists 'truncate
    (lambda (o)
      (write-json (hasheq 'source "fg-f4 traces/issues.jsonl (fg-v3-spec), POST /api/v3/project/{id}/issues records, reduced by compiler/lang/l3-loop.rkt vendor to the fields the L3 translator reads; the Authorization value is replaced by <credential>"
                          'source_sha256 sha 'aurora_equivalent (hash-ref mi 'aurora_equivalent)
                          'recorded_at (hash-ref mi 'recorded_at) 'traces traces) o)))
  (printf "vendored ~a traces from ~a\n" (length traces) sha))

(module+ main
  (require racket/cmdline)
  (command-line #:program "l3-loop"
                #:args (mode . rest)
                (case mode
                  [("prep") (prep (path->complete-path (car rest)) (if (pair? (cdr rest)) (cadr rest) "as-is"))]
                  [("replay") (replay (path->complete-path (car rest)) (cadr rest))]
                  [("x1-op") (x1-op (car rest) (and (member "--name-index" (cdr rest)) #t))]
                  [("vendor") (apply vendor rest)]
                  [else (error 'l3-loop "mode prep | vendor")])))
