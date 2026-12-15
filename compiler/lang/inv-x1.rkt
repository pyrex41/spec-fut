#lang rosette
;; inv-x1: the invariants of a `g2s 1` module, elaborated from dsl-read's S-IR and discharged by Z3
;; (G2S-08′; G2S-DAG row G2S-08, G2-DAG-PG row G2S-08′; G2S-DESIGN §2.7, §4.1, §4.2, §4.4;
;; DSL-KERNEL K11). tcb-report class: checked. Differentials: X2, the query elaboration against the
;; L2-validated Q-IR twins (lang/shen/kx/l2/c7-queries.json, run by g2s-kx --suite inv), and X3, this
;; module's claim reading against sir-eval's (lang/shen/sir-eval/inv.shen) on every L3 pre/post pair
;; (g2s-kx --suite l3), and X1-OP, the op semantics against the L3 loop (g2s-kx --suite x1op, below).
;; Mutants: checks/mutants/INV-M1.patch (X2), INV-M2.patch (X3), INV-M6..M8.patch (X1-OP).
;;
;; The IR. Everything an obligation reads comes from dsl-read of the hash-pinned source (G2S-R4): the
;; op (a deviation's replace forms are applied to the op as written, K11, and the result re-read),
;; its queries (elaborated here to Q-IR, `elab-query`), its qfns, defns, formatters, types, ports,
;; http-errors, tenant params, legacy rows and invariants. The obligation records the sha256 of the
;; source bytes dsl-read read and the provenance `dsl-read`; an IR of any other origin is red
;; (NONDSL-1, `check-provenance`). Schema facts the M1a column provision cannot state (keys,
;; identity, foreign keys: lang/shen/kx/l3/c7-l3.json `keys`, the L3 fixture's; the tenant param's
;; index: lang/shen/kx/inv/c7-facts.rktd) are inputs recorded by hash, not IR.
;;
;; X1 (step / inductive). One symbolic run of the op per variant, every Req answered symbolically
;; (DSL-KERNEL K11 "step"): a database of at most M rows per table (Q-sym cells, the column types'
;; domains; legacy-backed refines are NOT in the domain), every input, port answer, pipeline outcome,
;; lock answer (1, 0, NULL), port failure and text-cell write error a fresh variable; queries run by
;; q-interp under Q-sym on this module's Q-IR. Statements run guarded (no path explosion): a
;; response under guard g ends the run there and rolls back every open transaction (the dry-run outer
;; one included); DML is the PG-target statement (identity draw that never rolls back, primary key,
;; foreign keys, the tenant-param unique index under the column collation's key, int ranges, NOT
;; NULL; a text cell may fail as too-long/bad-string, an over-approximation); an error goes to the
;; on-arm, else to the enclosing swallow. wf: declared keys and foreign keys hold in pre, identity
;; counters above every id. Not modelled, so outside every PASS-bounded below (recorded per entry in
;; `scope`): environment outcomes (deadlock, lock-wait-timeout, the swallowed tx-lost continuation;
;; L3 does not cover them either, and the FK facts LOST-2 needs are G8), multi-request traces (G2E).
;;   step       unsat(domain ∧ wf ∧ premises ∧ assume ∧ ¬claim)
;;   inductive  unsat(domain ∧ wf ∧ premises ∧ assume ∧ claim(pre) ∧ ¬claim(post))
;;   expect (counterexample (witness h w) ...) (§4.4): ¬claim ∧ ¬∨wᵢ unsat (else FAIL, unwitnessed);
;;              each ¬claim ∧ wᵢ sat (else red: the hole vanished), its model decoded to a concrete
;;              fixture (the replay: g2s-kx --suite inv runs it through the L3 loop and sir-eval)
;;   trace      UNKNOWN (G2E)
;; Legacy rows are droppable premises (every live pre row satisfies the row predicate), cited by
;; legacy-cite's cumulative minimisation over the module's legacy rows (a row with no Q-sym premise is
;; excluded, with its reason); the final run is over exactly the cited set; each cited row's evidence
;; is legacy-cite's (audit-bound to a tenant dump's sha256, schema-enforced on a target claim whose PG
;; constraint legacy.rkt renders, else UNKNOWN). Levels: PASS-bounded, EXPECTED-FAIL(h...), FAIL,
;; UNKNOWN; every entry passes legacy-cite's check-obligation-entry and check-provenance.
;;
;;   racket compiler/lang/inv-x1.rkt run SRC OUT [-M N] [--audit TENANT DIR]... [--no-constraints]
;;                                       [--only ID]... [--queries-from FILE] [--drop-audit LR]...
;;     writes OUT (obligations JSON) and prints one "INV <id> <variant> <kind> <tenant> level=L ..." line
;;     per entry (and "RED ..." with exit 1 for an entry that is red). --no-constraints drops the
;;     generated PG constraints (the schema-enforced leg); --drop-audit drops that row's audit result from
;;     every tenant (the INV-M5′ control); --queries-from takes the queries' Q-IR from a
;;     fixture file instead of the elaboration (the NONDSL-1 control: red)
;;   racket compiler/lang/inv-x1.rkt x2 SRC TWINS   -> "X2 <query> equal|DIFFERENT" per query; exit 1 on a difference
;; X1-OP (the op semantics' own differential, `x1-op-check`, driven by l3-loop x1-op and g2s-kx --suite
;; x1op; mutants INV-M6..M8): every L3 case through sym-run / run-op with each draw pinned, its outcome
;; equal to the loop's. Every entry also records `schema_facts` (the key and index inputs by hash) and
;; `ir_sha256` (its queries' Q-IR), which check-provenance compares with dsl-read's elaboration.
(require racket/list racket/string racket/match racket/file racket/port racket/runtime-path json file/sha1
         rosette/solver/smt/z3
         (prefix-in bs: rosette/solver/smt/base-solver)
         (only-in rosette/solver/smt/server server-write server-read printf/current-server)
         "../vc-scope.rkt"
         (prefix-in r: (only-in racket/base box unbox set-box!))
         (only-in "../q-schema.rkt" parse-q-schema schema-table q-schema-tables q-table-cols q-col-name q-col-type type-collation)
         (only-in "../q-interp.rkt" q-interp krow krow-tuple krow-mult qdom qdom-key= qdom-fixpoint qdom-contains sql-null? tuple-key=? class-rep)
         (only-in "../q-dom.rkt" make-Q-sym Q-conc)
         (only-in "../q-coll.rkt" coll-key coll-le)
         "dsl-read.rkt"
         (only-in "g2s-decl.rkt" read-shen-forms bracket? bracket-items)
         (only-in "../legacy.rkt" load-legacy lr-id lr-insts lr-inst-table lr-inst-pred lr-policy
                  read-dump-dir audit-dump lr-result-id lr-result-violators render-pg-legacy)
         (only-in "../legacy-cite.rkt" obl premise-expr [evidence evidence-of] dataset-sha256 check-obligation-entry))
(provide load-variant elab-query module-queries claim-holds claim-view (struct-out cview) x3-line x3-invariants
         run-invariants check-provenance dsl-ir-sha x2-compare form->text x1-op-check)

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 15000)))

(define-runtime-path here ".")
(define root (simplify-path (build-path here 'up 'up)))
(define (R . ps) (apply build-path root ps))

(struct exn:inv exn:fail ())
(define (fail fmt . a) (raise (exn:inv (string-append "inv-x1: " (apply format fmt a)) (current-continuation-marks))))
(define (hex bs) (string-append* (for/list ([b bs]) (string-append (if (< b 16) "0" "") (number->string b 16)))))
(define (sha256-hex bs) (hex (sha256-bytes bs)))

;; NB: in #lang rosette `=>` is implication, so no cond clause here uses `=>`.
;; ================================================================ the module
;; a variant: as-is, or one deviation applied as written (its replace forms, K11: OLD occurs once)
(define (form->text x)
  (cond [(pair? x) (string-append "(" (string-join (map form->text x) " ") ")")]
        [(null? x) "()"]
        [(string? x) (string-append "\"" x "\"")]
        [(eq? x #t) "true"] [(eq? x #f) "false"]
        [(bracket? x) (string-append "[" (string-join (map form->text (bracket-items x)) " ") "]")]
        [else (format "~a" x)]))
(define (apply-deviation bs dev)
  (define forms (read-shen-forms bs))
  (define d (or (for/first ([f forms] #:when (and (pair? f) (eq? (car f) 'deviation) (eq? (cadr f) dev))) f)
                (fail "no deviation ~a" dev)))
  (define reps (for/list ([c (cddr d)] #:when (and (pair? c) (eq? (car c) 'replace))) (cdr c)))
  (define (count x old) (cond [(equal? x old) 1] [(pair? x) (for/sum ([y x]) (count y old))] [else 0]))
  (define (subst x old new) (cond [(equal? x old) new] [(pair? x) (map (lambda (y) (subst y old new)) x)] [else x]))
  (define out
    (for/list ([f forms])
      (if (and (pair? f) (eq? (car f) 'op))
          (for/fold ([g f]) ([r reps])
            (unless (= (count g (car r)) 1) (fail "~a: a replace target occurs ~a times" dev (count g (car r))))
            (subst g (car r) (cadr r)))
          f)))
  (string->bytes/utf-8 (string-join (for/list ([f out]) (form->text f)) "\n")))

;; md: the S-IR forms of one variant; sha: the source bytes' sha256 (G2S-R4); prov: 'dsl-read
(struct md (sha variant forms op types fns fmts queries qfns ports errors tparams legacy invs) #:transparent)
(define (load-variant bs variant)
  (define src-sha (sha256-hex bs))
  (define text (if (equal? variant "as-is") bs (apply-deviation bs (string->symbol variant))))
  (define forms (sir-module-forms (dsl-read text)))
  (define (heads h) (for/list ([f forms] #:when (and (pair? f) (eq? (car f) h))) f))
  (define (by-name h) (for/hash ([f (heads h)]) (values (cadr f) f)))
  (define ops (heads 'op))
  (unless (= (length ops) 1) (fail "one op per module (~a)" (length ops)))
  (md src-sha variant forms (car ops) (by-name 'type) (by-name 'fn) (by-name 'formatter) (by-name 'query)
      (by-name 'qfn) (by-name 'port)
      (for/hash ([f (heads 'http-error)]) (values (cadr f) (cadr (assq 'status (cddr f)))))
      (map cadr (heads 'tenant-param)) (heads 'legacy) (heads 'invariant)))
(define (clause k cs) (for/first ([c cs] #:when (and (pair? c) (eq? (car c) k))) (cdr c)))
(define (enum-code m t c)
  (match (hash-ref (md-types m) t (lambda () (fail "no type ~a" t)))
    [(list 'type _ (list 'enum _ ... (list 'cases cs ...)))
     (or (for/first ([x cs] #:when (eq? (car x) c)) (cadr x)) (fail "no case ~a of ~a" c t))]
    [_ (fail "~a is no enum" t)]))
(define (split-dot s) (let ([p (string-split (symbol->string s) "." #:trim? #f)]) (values (string->symbol (car p)) (cdr p))))

;; ================================================================ X2: S-IR query -> Q-IR
;; select/group over one (from T a) with a where; and/or fold to the right (the twins' shape); a qfn
;; call is inlined with its row parameter renamed; (enum t c) is its storage code; a param keeps its
;; Q-IR type (int, text, bool) from its declared type.
(define (qtype-of m t)
  (match t
    ['bool "bool"] ['boolean "bool"] ['i64 "int"]
    [(list 'int _ ...) "int"]
    [(list 'option u) (qtype-of m u)]
    [(? symbol?)
     (match (hash-ref (md-types m) t (lambda () (fail "no type ~a" t)))
       [(list 'type _ (list 'newtype u)) (qtype-of m u)]
       [(list 'type _ (list 'enum _ ...)) "int"]
       [(list 'type _ (list 'text _ ...)) "text"]
       [(list 'type _ (list 'bool _ ...)) "bool"]
       [(list 'type _ (list 'date)) "text"]
       [(list 'type _ (list 'int _ ...)) "int"]
       [d (fail "no Q-IR type for ~s" d)])]
    [_ (fail "no Q-IR type for ~s" t)]))
(define (elab-query m q)
  (match-define (list* 'query name cs) q)
  (define params (for/list ([p (or (clause 'params cs) '())]) (list (symbol->string (car p)) (qtype-of m (cadr p)))))
  (define (fold op xs) (if (null? (cdr xs)) (car xs) (list op (car xs) (fold op (cdr xs)))))
  (define (pred alias rowmap vals e)
    (define (ref x)
      (define-values (b fs) (split-dot x))
      (cond [(and (pair? fs) (assq b rowmap)) (if (eq? (cdr (assq b rowmap)) alias) (car fs) (fail "~a: alias ~a" name b))]
            [(assq x vals) (cdr (assq x vals))]
            [(assoc (symbol->string x) params) (let ([p (assoc (symbol->string x) params)]) (list "param" (car p) (cadr p)))]
            [else (fail "~a: unbound ~a" name x)]))
    (let go ([e e])
      (match e
        [(? exact-integer? n) n]
        [(? symbol? x) (ref x)]
        [(list 'enum t c) (enum-code m t c)]
        [(list (and o (or 'and 'or)) xs ...) (fold (symbol->string o) (map go xs))]
        [(list 'not x) (list "not" (go x))]
        [(list (and o (or '= '!= '< '<= '> '>= 'contains)) a b) (list (symbol->string o) (go a) (go b))]
        [(list (and o (or 'is-null 'not-null)) a) (list (symbol->string o) (go a))]
        [(list (? symbol? f) args ...)
         #:when (hash-ref (md-qfns m) f #f)
         (match-define (list 'qfn _ ps body) (hash-ref (md-qfns m) f))
         (define-values (rows vs)
           (for/fold ([rows '()] [vs '()]) ([p ps] [a args])
             (define t (cadr p))
             (if (hash-ref (md-types m) t #f)
                 (values rows (cons (cons (car p) (go a)) vs))
                 (if (memq t '(bool boolean)) (values rows (cons (cons (car p) (go a)) vs))
                     (values (cons (cons (car p) (cdr (assq a rowmap))) rows) vs)))))
         (pred alias (append rows rowmap) (append vs vals) body)]
        [_ (fail "~a: no Q-IR for ~s" name e)])))
  (define (from-where w)
    (match w
      [(list 'where (list 'from t a) p) (values (symbol->string t) a (pred a (list (cons a a)) '() p))]
      [_ (fail "~a: body source ~s" name w)]))
  (define (col a e) (let-values ([(b fs) (split-dot e)]) (if (and (eq? b a) (= 1 (length fs))) (car fs) (fail "~a: column ~a" name e))))
  (define spec
    (match (car (clause 'body cs))
      [(list 'select w items ...)
       (define-values (t a p) (from-where w))
       (list "project" (for/list ([it items])
                         (define c (col a (cadr it)))
                         (if (equal? c (symbol->string (car it))) c (list "as" c (symbol->string (car it)))))
             (list "filter" p (list "scan" t)))]
      [(list 'group w (list 'keys) (list 'aggs ags ...))
       (define-values (t a p) (from-where w))
       (list "group" '() '() (for/list ([g ags]) (match g [(list n (list 'max e)) (list (symbol->string n) (list "max" (col a e)))]
                                                   [_ (fail "~a: aggregate ~s" name g)]))
             (list "filter" p (list "scan" t)))]
      [b (fail "~a: body ~s" name b)]))
  (hasheq 'name (symbol->string name) 'params params 'spec spec))
;; the queries' Q-IR: elaborated from the module (dsl-read), or, with `queries-from` set (the NONDSL-1
;; control), read from a fixture file; the entry's provenance then names that file
(define queries-from (make-parameter #f))
(define (module-queries m)
  (if (queries-from)
      (for/hash ([q (hash-ref (call-with-input-file (queries-from) read-json) 'queries)])
        (values (string->symbol (hash-ref q 'name)) (hasheq 'name (hash-ref q 'name) 'params (hash-ref q 'params) 'spec (hash-ref q 'spec))))
      (for/hash ([(n q) (in-hash (md-queries m))]) (values n (elab-query m q)))))

;; X2: every elaborated query equals its twin (params and spec)
(define (x2-compare m twins-path)
  (define tw (for/hash ([q (hash-ref (call-with-input-file twins-path read-json) 'queries)])
               (values (string->symbol (hash-ref q 'name)) q)))
  (for/list ([(n e) (in-hash (module-queries m))])
    (define t (hash-ref tw n #f))
    (list n (and t (equal? (hash-ref e 'params) (hash-ref t 'params)) (equal? (hash-ref e 'spec) (hash-ref t 'spec))))))

;; ================================================================ schema and domains
;; q-schema from the module's table forms: int family -> int, text -> text under its collation,
;; bool -> bool, date -> text (an opaque encoding)
(define (dsl-col-info m c)       ; -> (values qtype-json lo hi enum-codes)
  (let loop ([t c])
    (match t
      [(list 'int n 'signed _ ...) (values "int" (- (expt 2 (sub1 n))) (sub1 (expt 2 (sub1 n))) #f)]
      [(list 'int n 'unsigned _ ...) (values "int" 0 (sub1 (expt 2 n)) #f)]
      ['bool (values "bool" #f #f #f)]
      [(? symbol?)
       (match (hash-ref (md-types m) t (lambda () (fail "no type ~a" t)))
         [(list 'type _ (list 'newtype (list 'int n s (list 'min lo))))
          (let-values ([(q l h e) (loop (list 'int n s))]) (values q (max l lo) h e))]
         [(list 'type _ (list 'newtype u)) (loop u)]
         [(list 'type _ (list 'enum _ ... (list 'cases cs ...))) (values "int" #f #f (map cadr cs))]
         [(list 'type _ (list 'text _ cs coll)) (values (list "text" (symbol->string coll)) #f #f #f)]
         [(list 'type _ (list 'bool _ ...)) (values "bool" #f #f #f)]
         [(list 'type _ (list 'date)) (values (list "text" #f) #f #f #f)]
         [(list 'type _ (list 'int _ ...)) (loop (caddr (hash-ref (md-types m) t)))]
         [d (fail "column type ~s" d)])]
      [_ (fail "column type ~s" t)])))
(struct tcol (name qtype nullable? lo hi enum) #:transparent)
(struct tmeta (name cols primary fks identity unique) #:transparent)
(define (schema-of m keys facts)
  (define tables
    (for/list ([f (md-forms m)] #:when (and (pair? f) (eq? (car f) 'table)))
      (define n (symbol->string (cadr f)))
      (define cols
        (for/list ([c (clause 'columns (cddr f))])
          (match-define (list cn ct nl) c)
          (define-values (q lo hi en) (dsl-col-info m ct))
          (tcol (symbol->string cn) q (eq? nl 'null) lo hi en)))
      (define k (hash-ref keys (string->symbol n) (hash)))
      (define uniq (for/list ([u facts] #:when (equal? (cadr u) n)) u))
      (tmeta n cols (hash-ref k 'primary '()) (hash-ref k 'fks '())
             (for/first ([(c v) (in-hash (hash-ref k 'defaults (hash)))] #:when (equal? v "identity")) (symbol->string c))
             uniq)))
  (define qs
    (parse-q-schema
     (hasheq 'tables
             (for/list ([t tables])
               (hasheq 'name (tmeta-name t)
                       'columns (for/list ([c (tmeta-cols t)])
                                  (define q (tcol-qtype c))
                                  (define base (hasheq 'name (tcol-name c) 'not_null (not (tcol-nullable? c))))
                                  (match q
                                    [(list "text" #f) (hash-set base 'type "text")]
                                    [(list "text" coll) (hash-set (hash-set base 'type "text") 'collation coll)]
                                    [_ (hash-set base 'type q)])))))))
  (values (for/hash ([t tables]) (values (tmeta-name t) t)) qs))

;; ================================================================ the symbolic run
(struct srow (live cells) #:transparent)
;; db: table -> list of srow; ctr: table -> identity counter; stk: open transactions, innermost first,
;; each (guard . db); env: name -> value; st/et: the response status and error tag (0 / 'none before
;; any response); rch: (kind . label) -> reached; emi: port -> emitted
(struct S (db ctr stk env st et rch emi) #:transparent)

(define-syntax-rule (gif c a b) (if c a b))
(define-syntax-rule (gif2 c a b) (if c a b))
(define (fresh-int) (define-symbolic* i integer?) i)
;; type safety: an evaluation's assertions (an operation on NULL, a non-number) collected per check;
;; each must hold on every path the domain and wf admit, else the reading is refused
(define safety (make-parameter #f))
(define (typed th [label "?"] [guard #t])
  (define r (with-vc vc-true (th)))
  (when (failed? r) (raise (result-value r)))
  ;; the evaluation's assertions matter only where its guard holds. No `assume`: Rosette simplifies
  ;; under an assumption, and a value built so is wrong off it, where the guarded state is still read
  (define st (result-state r))
  (set-box! (safety) (cons (cons label (=> guard (=> (vc-assumes st) (vc-asserts st)))) (unbox (safety))))
  (result-value r))
(define (safe! base what)
  (for ([la (unbox (safety))] #:unless (concrete-true? (cdr la)))
    (unless (unsat? (sat-of base (! (cdr la))))
      (fail "~a: a feasible path is ill-typed at ~a" what (car la))))
  (set-box! (safety) '()))
(define (fresh-bool) (define-symbolic* b boolean?) b)

;; the world of one run: the Q-sym domain (one key/contains function per collation), the text
;; literals, the uninterpreted text functions and formatters, the free variables
(struct world (D lits ufs vars log) #:transparent)
(define (new-world M) (world (if (x1d) (x1d-domain M) (make-Q-sym M)) (make-hash) (make-hash) (make-hash) (r:box '())))
;; replay-exactness (log!): constraints under which the L3 loop runs a model as a concrete fixture
(define (uf-app f vs) (if (apply || (map sql-null? vs)) 'null (apply f vs)))
;; an unlifted box: a constraint logged inside a symbolic branch is kept unconditionally (it only narrows
;; the replay's model space), and the log never becomes a union
(define (log! w c) (r:set-box! (world-log w) (cons c (r:unbox (world-log w)))))
(define (lit w s) (if (x1d) (xd-enc! s) (hash-ref! (world-lits w) s (lambda () (fresh-int)))))
(define (uf w name arity [out integer?])
  (if (x1d) (x1d-uf name)
  (hash-ref! (world-ufs w) (cons name arity)
             (lambda ()
               (define-symbolic* f (apply ~> (append (make-list arity integer?) (list out))))
               f))))
;; a free variable of the run, with its kind (int | bool | text | lock) for the model's decoding
(define (var! w name v [kind #f]) (hash-set! (world-vars w) name (cons kind v)) v)

;; ---------------------------------------------------------------- X1-OP: run-op against the L3 loop
;; The differential of the op semantics below (sym-run / run-op), the code every X1 verdict rests on.
;; One L3 case pins each fresh value run-op draws, at its own draw site, by name: (input x),
;; (answer v), (pfail v), (lock v), dry, (pipe step err), (tparam p); the pre database is the case's
;; seed (every row live) and the identity counters its counters. Text is an injective integer
;; encoding of the case's strings; the Q-sym key function is constrained to coll-key's classes over
;; them; trim, blank?, today-of, the formatters and a text cell's write error are the loop's, on the
;; decoded strings. Run-op's outcome (status, error tag, post rows in order, counters, the DML
;; statements reached, the ports emitted) must equal the loop's for every assignment the domain,
;; wf and these constraints admit (`x1-op-check`; l3-loop x1-op, g2s-kx --suite x1op).
(struct xd (pins enc dec db0 ctr0 text-err procs) #:transparent)
(define x1d (make-parameter #f))
(define (xd-enc! s)
  (define x (x1d))
  (hash-ref! (xd-enc x) s (lambda () (define k (+ 1000000000 (hash-count (xd-enc x)))) (hash-set! (xd-dec x) k s) k)))
(define (xd-val v) (if (string? v) (xd-enc! v) v))
(define (xd-str v)
  (unless (and (concrete? v) (exact-integer? v)) (fail "x1-op: a symbolic text argument ~a" v))
  (hash-ref (xd-dec (x1d)) v (lambda () (fail "x1-op: no string is encoded as ~a" v))))
(define (pin name thunk) (if (x1d) ((xd-pins (x1d)) name) (thunk)))
(define (x1d-uf name)
  (define f (hash-ref (xd-procs (x1d)) name (lambda () (fail "x1-op: no text function ~a" name))))
  (lambda (a) (xd-val (f (xd-str a)))))
(define (x1d-fmt m f vs)
  (match-define (list* 'formatter _ ps _) (hash-ref (md-fmts m) f))
  (if (ormap sql-null? vs) 'null
      (xd-val ((hash-ref (xd-procs (x1d)) 'fmt) f (for/list ([p ps] [v vs]) (if (equal? (qtype-of m (cadr p)) "text") (xd-str v) v))))))
;; the Q-sym domain at the concrete key function: Q-sym's fixpoint, and key=, le and dedupe as Q-sym
;; builds them (q-dom.rkt make-sym-key=, make-sym-dedupe) with key_c := coll-key on the decoded text;
;; contains_c := Q-conc's (coll-contains?) on the decoded text
(define (x1d-domain M)
  (define (key= a b type)
    (define c (type-collation type))
    (cond [(eq? type 'bool) (<=> a b)]
          [c (equal? (coll-key c (xd-str a)) (coll-key c (xd-str b)))]
          [else (= a b)]))
  (define (le a b type)
    (define c (type-collation type))
    (if c (coll-le c (xd-str a) (xd-str b)) (<= a b)))
  (define (dedupe rows types)
    (for/list ([ri rows] [i (in-naturals)])
      (define seen? (for/fold ([acc #f]) ([j (in-range i)])
                      (define rj (list-ref rows j))
                      (|| acc (&& (> (krow-mult rj) 0) (tuple-key=? key= (krow-tuple rj) (krow-tuple ri) types)))))
      (krow (class-rep le key= rows i types) (if (&& (> (krow-mult ri) 0) (! seen?)) 1 0))))
  (qdom (qdom-fixpoint (make-Q-sym M)) key= le (lambda (x p type) ((qdom-contains Q-conc) (xd-str x) (xd-str p) type)) dedupe))
(define (x1d-text-err tm c v)
  (define (err? s) ((xd-text-err (x1d)) (tmeta-name tm) (tcol-name c) s))
  (cond [(sql-null? v) #f]
        [(concrete? v) (err? (xd-str v))]
        [else (apply || (for/list ([(k s) (in-hash (hash-copy (xd-dec (x1d))))] #:when (err? s)) (= v k)))]))

(define (text-of x) (match x [(list 'text cps ...) (list->string (map integer->char cps))] [_ #f]))
(define (nullable-cell w nl? v) (if nl? (let ([n (fresh-bool)]) (if n 'null v)) v))

;; a cell of a column, in its domain: -> (values cell domain-constraint)
(define (sym-cell w c)
  (define v (match (tcol-qtype c) ["bool" (fresh-bool)] [_ (fresh-int)]))
  (unless (equal? (tcol-qtype c) "bool") (log! w (&& (<= -1000 v) (<= v 1000))))
  (define dom (cond [(tcol-enum c) (apply || (for/list ([k (tcol-enum c)]) (= v k)))]
                    [(tcol-lo c) (&& (<= (tcol-lo c) v) (<= v (tcol-hi c)))]
                    [else #t]))
  (values (nullable-cell w (tcol-nullable? c) v) dom))

(define (col-index tm c) (or (index-of (map tcol-name (tmeta-cols tm)) c) (fail "~a: no column ~a" (tmeta-name tm) c)))
(define (cell r tm c) (list-ref (srow-cells r) (col-index tm c)))
(define (vals= a b) (if (|| (sql-null? a) (sql-null? b)) (&& (sql-null? a) (sql-null? b)) (equal? a b)))
(define (key-eq w tm c a b)
  (define t (q-col-type (findf (lambda (qc) (equal? (q-col-name qc) c)) (q-table-cols (schema-table (current-qs) (tmeta-name tm))))))
  ((qdom-key= (world-D w)) a b t))
(define current-qs (make-parameter #f))
(define (key-eq* w tm c a b) (if (|| (sql-null? a) (sql-null? b)) #f (key-eq w tm c a b)))

;; the run: -> run
(struct run (m w tms qs pre post S dom wf inputs dry tparams) #:transparent)

(define (sym-run m M keys facts)
  (parameterize ([safety (box '())])
  (define w (new-world M))
  (define-values (tms qs) (schema-of m keys facts))
  (parameterize ([current-qs qs])
    (define dom '())
    (define (dom! c) (set! dom (cons c dom)))
    ;; pre: M rows per table
    (define pre
      (if (x1d)
          (for/hash ([(n tm) (in-hash tms)])
            (values n (for/list ([row (hash-ref (xd-db0 (x1d)) n '())])
                        (unless (= (length row) (length (tmeta-cols tm))) (fail "x1-op: a ~a seed row of ~a cells" n (length row)))
                        (srow #t (map xd-val row)))))
          (for/hash ([(n tm) (in-hash tms)])
            (values n (for/list ([_i (in-range M)])
                        (define live (fresh-bool))
                        (srow live (for/list ([c (tmeta-cols tm)]) (let-values ([(v d) (sym-cell w c)]) (dom! (=> live d)) v))))))))
    (define ctr0 (for/hash ([(n tm) (in-hash tms)] #:when (tmeta-identity tm))
                   (values n (if (x1d) (hash-ref (xd-ctr0 (x1d)) n (lambda () (fail "x1-op: no counter of ~a" n))) (fresh-int)))))
    ;; wf: keys and foreign keys hold in pre; identity counters above every id
    (define wf
      (append*
       (for/list ([(n tm) (in-hash tms)])
         (define rows (hash-ref pre n))
         (append
          (for*/list ([k (cons (tmeta-primary tm) '())] #:when (pair? k)
                      [i (in-range (length rows))] [j (in-range i)])
            (define a (list-ref rows i)) (define b (list-ref rows j))
            (! (&& (srow-live a) (srow-live b) (apply && (for/list ([c k]) (vals= (cell a tm c) (cell b tm c)))))))
          (for/list ([f (tmeta-fks tm)])
            (match-define (list _ cs pt pcs) f)
            (define ptm (hash-ref tms pt))
            (apply && (for/list ([r rows])
                        (=> (&& (srow-live r) (! (apply || (for/list ([c cs]) (sql-null? (cell r tm c))))))
                            (apply || (for/list ([p (hash-ref pre pt)])
                                        (&& (srow-live p) (apply && (for/list ([c cs] [pc pcs]) (vals= (cell r tm c) (cell p ptm pc)))))))))))
          (if (tmeta-identity tm)
              (list (apply && (>= (hash-ref ctr0 n) 0)
                           (for/list ([r rows]) (=> (srow-live r) (>= (hash-ref ctr0 n) (cell r tm (tmeta-identity tm)))))))
              '())))))
    (define tparams (for/hash ([p (md-tparams m)]) (values p (let ([b (var! w p (pin (list 'tparam p) fresh-bool) 'bool)]) (log! w (! b)) b))))
    ;; the tenant-param unique indexes hold in pre when their param is set
    (define wf-uniq
      (for*/list ([(n tm) (in-hash tms)] [u (tmeta-unique tm)])
        (match-define (list p _t cs) u)
        (=> (hash-ref tparams p) (unique-holds w tm (hash-ref pre n) cs))))
    (define-values (S1 g-end inputs dry) (apply values (typed (lambda () (call-with-values (lambda () (run-op m w tms pre ctr0 tparams dom!)) list)))))
    ;; distinct string literals have distinct encodings (raw text equality)
    (define ls (hash-values (world-lits w)))
    (for* ([i (in-range (length ls))] [j (in-range i)]) (dom! (! (= (list-ref ls i) (list-ref ls j)))))
    ;; replay: a text input or port answer is no literal of the op (inputs arrive decoded: never "")
    (for* ([(n kv) (in-hash (world-vars w))] #:when (eq? (car kv) 'text) [l ls])
      (log! w (if (sql-null? (cdr kv)) #t (! (= (cdr kv) l)))))
    (define base (append dom wf wf-uniq))
    (unless (unsat? (sat-of base g-end)) (fail "~a: a path ends with no response" (md-variant m)))
    (safe! base "the op run")
    (run m w tms qs pre (S-db S1) S1 dom (append wf wf-uniq) inputs dry tparams))))

;; no two live rows with the key columns all non-NULL and equal (text under the column key)
(define (unique-holds w tm rows cs)
  (apply && (for*/list ([i (in-range (length rows))] [j (in-range i)])
              (define a (list-ref rows i)) (define b (list-ref rows j))
              (! (&& (srow-live a) (srow-live b)
                     (apply && (for/list ([c cs])
                                 (define x (cell a tm c)) (define y (cell b tm c))
                                 (key-eq* w tm c x y))))))))

;; ---------------------------------------------------------------- statements
(define (run-op m w tms pre ctr0 tparams dom!)
  (define op-cs (cddr (md-op m)))
  (define inputs (make-hash))
  (define dry (var! w 'dry (pin 'dry fresh-bool) 'bool))
  (define (bind s g x v) (struct-copy S s [env (hash-set (S-env s) x (if (hash-has-key? (S-env s) x) (gif g v (hash-ref (S-env s) x)) v))]))
  (define (bind-rec s g x fs) (for/fold ([s s]) ([f fs]) (bind s g (string->symbol (format "~a.~a" x (car f))) (cdr f))))
  (define (lookup s x)
    (hash-ref (S-env s) x (lambda () (fail "unbound ~a" x))))
  (define (rollback-all db stk) (for/fold ([d db]) ([e stk]) (db-merge (car e) (cdr e) d)))
  ;; a response under guard g: status n, tag e; every open transaction rolled back
  (define (end s g n e)
    (struct-copy S s [st (gif g n (S-st s))] [et (gif g e (S-et s))]
                 [db (db-merge g (rollback-all (S-db s) (S-stk s)) (S-db s))]))
  (define (status-of e) (hash-ref (md-errors m) e (lambda () (fail "no http-error ~a" e))))
  (define (reach s g k) (struct-copy S s [rch (hash-update (S-rch s) k (lambda (o) (|| o g)) #f)]))
  ;; values
  (define (ev s e)
    (match e
      [(? exact-integer? n) n]
      ['true #t] ['false #f] ['unit 'unit]
      [(? string? x) (lit w x)]
      [(list 'text _ ...) (lit w (text-of e))]
      [(? symbol? x) (lookup s x)]
      [(list 'ctor 'none) 'null]
      [(list 'ctor 'some x) (ev s x)]
      [(list 'enum t c) (enum-code m t c)]
      [(list 'record (list f x) ...) (for ([y x]) (ev s y)) 'unit]
      [(list 'and as ...) (apply && (map (lambda (a) (ev s a)) as))]
      [(list 'or as ...) (apply || (map (lambda (a) (ev s a)) as))]
      [(list 'not a) (! (ev s a))]
      [(list 'if c a b) (gif (ev s c) (ev s a) (ev s b))]
      [(list 'some-is x k) (let ([v (ev s x)] [kk (ev s k)]) (gif (sql-null? v) #f (= v kk)))]
      [(list 'get-or x d) (let ([v (ev s x)] [dv (ev s d)]) (gif (sql-null? v) dv v))]
      [(list 'blank? x) (let ([y ((uf w 'blank? 1 boolean?) (ev s x))]) (log! w (! y)) y)]
      [(list 'trim x) (let* ([a (ev s x)] [y ((uf w 'trim 1) a)]) (log! w (= y a)) y)]
      [(list 'today-of x) (uf-app (uf w 'today-of 1) (list (ev s x)))]
      [(list (? symbol? f) args ...)
       (define vs (map (lambda (a) (ev s a)) args))
       (cond [(hash-ref (md-fns m) f #f) (call-fn (hash-ref (md-fns m) f) vs)]
             [(hash-ref (md-fmts m) f #f) (if (x1d) (x1d-fmt m f vs) (uf-app (uf w f (length vs)) vs))]
             [else (fail "no meaning for ~s" e)])]
      [_ (fail "no meaning for ~s" e)]))
  ;; defn: clauses in order; an option argument is NULL (none) or its value (some)
  (define (call-fn fn vs)
    (match-define (list* 'fn f (list 'sig (list 'args ts ...) _) cls) fn)
    (let loop ([cls cls])
      (match cls
        ['() (fail "~a: no clause matches" f)]
        [(cons (list 'clause (list 'pats ps ...) body more ...) rest)
         (unless (null? more) (fail "~a: a guarded clause" f))
         (define-values (ok b)
           (for/fold ([ok #t] [b '()]) ([p ps] [a vs])
             (match p
               ['_ (values ok b)]
               [(? symbol? x) (values ok (cons (cons x a) b))]
               [(? exact-integer? n) (values (&& ok (gif (sql-null? a) #f (= a n))) b)]
               [(list 'ctor 'none) (values (&& ok (sql-null? a)) b)]
               [(list 'ctor 'some (? symbol? x)) (values (&& ok (! (sql-null? a))) (cons (cons x a) b))]
               [_ (fail "~a: pattern ~s" f p)])))
         (if (null? rest) (fn-ev body b) (gif ok (fn-ev body b) (loop rest)))])))
  (define (fn-ev e b)
    (match e
      [(? exact-integer? n) n] ['true #t] ['false #f]
      [(? symbol? x) (cdr (or (assq x b) (fail "defn unbound ~a" x)))]
      [(list 'add x y) (+ (fn-ev x b) (fn-ev y b))]
      [(list 'sub x y) (- (fn-ev x b) (fn-ev y b))]
      [_ (fail "defn body ~s" e)]))
  ;; queries: q-interp under Q-sym over the current database -> list of (live . alist)
  (define qir (module-queries m))
  (define (query s q args)
    (define j (hash-ref qir q (lambda () (fail "no query ~a" q))))
    (define qf (hash-ref (md-queries m) q))
    (define penv (for/hash ([p (hash-ref j 'params)] [a args]) (values (car p) a)))
    (define db (for/hash ([(n rs) (in-hash (S-db s))])
                 (values n (for/list ([r rs]) (krow (srow-cells r) (gif (srow-live r) 1 0))))))
    (define out (q-interp (world-D w) (hash-ref j 'spec) db (current-qs) penv))
    (define names (match (clause 'result (cddr qf)) [(list (list 'record (list f _ ...) ...)) f]))
    (for/list ([r out]) (cons (> (krow-mult r) 0) (map cons names (krow-tuple r)))))
  ;; the first live row, field by field (ite chain); -> (values found fields)
  (define (first-live rows names)
    (values (apply || (map car rows))
            (for/list ([n names])
              (cons n (for/foldr ([acc 'null]) ([r rows]) (gif (car r) (cdr (assq n (cdr r))) acc))))))
  ;; ctx: hash 'check -> box of (guard . tag) | #f; 'swallow -> (box of caught guards) | #f; 'catches
  (define (stmts ss s g ctx)
    (for/fold ([s s] [g g]) ([x ss]) (stmt x s g ctx)))
  (define (scoped s0 s) (struct-copy S s [env (S-env s0)]))
  (define (failing s g e ctx)         ; a fail statement under g
    (cond [(hash-ref ctx 'check #f) (let ([bx (hash-ref ctx 'check)]) (set-box! bx (cons (cons g e) (unbox bx))) (values s #f))]
          [else (values (end s g (status-of e) e) #f)]))
  (define (raise-err s g kind ctx)    ; an SQL error (kind 'sql) or a port failure ('port) under g
    (define sw (hash-ref ctx 'swallow #f))
    (cond [(and sw (or (eq? kind 'sql) (eq? (hash-ref ctx 'catches) 'throwable)))
           (set-box! sw (cons g (unbox sw))) s]
          [else #f]))
  ;; each statement's type assertions are recorded under its guard (`typed`), so an operation that is
  ;; ill-typed only off the path (a field of a row that was not found) is not a finding
  (define (stmt x s g ctx)
    (if (concrete-false? g)
        (values s #f)
        (apply values (typed (lambda () (call-with-values (lambda () (stmt1 x s g ctx)) list))
                             (let ([t (form->text x)]) (substring t 0 (min 100 (string-length t)))) g))))
  (define (stmt1 x s g ctx)
    (match x
      [(list 'let (? symbol? v) e) (values (bind s g v (ev s e)) g)]
      [(list 'seq ss ...) (stmts ss s g ctx)]
      [(list 'let-port v p o a)
       (ev s a)
       (define pf (hash-ref (md-ports m) p (lambda () (fail "no port ~a" p))))
       (define out (cadr (assq 'out (cdddr (assq 'op (cddr pf))))))
       (define qt (with-handlers ([exn:inv? (lambda (_) "opaque")]) (qtype-of m out)))
       (define ans (match qt
                     ["bool" (pin (list 'answer v) fresh-bool)]
                     ["int" (let ([i (pin (list 'answer v) fresh-int)]) (define-values (_q lo hi _e) (dsl-col-info m out))
                              (when lo (dom! (&& (<= lo i) (<= i hi)))) (log! w (&& (<= -1000 i) (<= i 1000))) i)]
                     [_ (pin (list 'answer v) fresh-int)]))
       (var! w v ans (match qt ["bool" 'bool] ["int" 'int] [_ (if (eq? out 'instant) 'instant 'text)]))
       (define fails (match (clause 'failure (cddr pf)) [(list (list 'propagate n)) n] [_ (fail "port ~a: failure policy" p)]))
       (define pfail (pin (list 'pfail v) fresh-bool))
       (log! w (! pfail))
       (define s1 (bind s g v ans))
       (define gf (&& g pfail))
       (define caught (raise-err s1 gf 'port ctx))
       (values (or caught (end s1 gf fails 'port-failure)) (&& g (! pfail)))]
      [(list 'read-one v q (list args ...) more ...)
       (define rows (query s q (map (lambda (a) (ev s a)) args)))
       (define names (map car (cdr (car rows))))
       (define-values (found fs) (first-live rows names))
       (define s1 (bind-rec s (&& g found) v fs))
       (match (clause 'or more)
         [#f (values s1 g)]   ; cardinality one: a group with no keys always has its row
         [arm (define-values (s2 g2) (stmts arm s1 (&& g (! found)) ctx))
              (values s2 (|| (&& g found) g2))])]
      [(list 'decode-vocab v _ label (list q args ...) more ...)
       (define l (ev s label))
       (define rows (query s q (map (lambda (a) (ev s a)) args)))
       (define lt (q-col-type (findf (lambda (c) (equal? (q-col-name c) "label"))
                                     (q-table-cols (schema-table (current-qs) (scan-of (hash-ref (hash-ref qir q) 'spec)))))))
       (define hits (for/list ([r rows])
                      (define lab (cdr (assq 'label (cdr r))))
                      (define k ((qdom-key= (world-D w)) lab l lt))
                      (log! w (<=> k (= lab l)))
                      (&& (car r) k)))
       (define found (apply || hits))
       (define code (for/foldr ([acc 'null]) ([r rows] [h hits]) (gif h (cdr (assq 'code (cdr r))) acc)))
       (define s1 (bind s (&& g found) v code))
       (match (clause 'or more)
         [#f (fail "decode-vocab ~a: no or-arm" v)]
         [arm (define-values (s2 g2) (stmts arm s1 (&& g (! found)) ctx))
              (values s2 (|| (&& g found) g2))])]
      [(list 'when c ss ...) (let ([cv (ev s c)]) (branch s g cv ss ctx))]
      [(list 'unless c ss ...) (let ([cv (ev s c)]) (branch s g (! cv) ss ctx))]
      [(list 'if c a b)
       (define cv (ev s c))
       (define-values (s1 g1) (stmt a s (&& g cv) ctx))
       (define-values (s2 g2) (stmt b (scoped s s1) (&& g (! cv)) ctx))
       (values (scoped s s2) (|| g1 g2))]
      [(list 'tx cs ...)
       (define body (filter (lambda (y) (not (and (pair? y) (eq? (car y) 'on-env)))) cs))
       (define s1 (struct-copy S s [stk (cons (cons g (S-db s)) (S-stk s))]))
       (define-values (s2 g2) (stmts body s1 g ctx))
       ;; the end commits, except on a dry request with no open outer transaction (rolled back)
       (define outer (cdr (S-stk s2)))
       (define rb (&& g2 dry (! (apply || (map car outer)))))
       (values (struct-copy S s2 [stk outer] [db (db-merge rb (cdar (S-stk s2)) (S-db s2))]) g2)]
      [(list 'lock v l k)
       (ev s k)
       (match-define (cons ln lv) (pin (list 'lock v) (lambda () (let* ([lv (fresh-int)] [ln (fresh-bool)]) (cons ln lv)))))
       (dom! (|| (= lv 0) (= lv 1)))
       (var! w v (cons ln lv) 'lock)
       (values (bind s g v (gif ln 'null lv)) g)]
      [(list 'insert v tb cls ...) (dml-insert s g v (symbol->string tb) cls ctx)]
      [(list 'update-present v tb cls ...) (dml-update s g v (symbol->string tb) cls ctx)]
      [(list 'swallow cs ...)
       (define defaults (for/list ([y cs] #:when (and (pair? y) (eq? (car y) 'default))) (cdr y)))
       (define catches (car (clause 'catches cs)))
       (define body (filter (lambda (y) (not (and (pair? y) (memq (car y) '(as catches default))))) cs))
       (define bx (box '()))
       (define-values (s1 g1) (stmts body s g (hash-set (hash-set ctx 'swallow bx) 'catches catches)))
       (define gc (apply || (unbox bx)))
       (define s2 (for/fold ([acc (scoped s s1)]) ([d defaults])
                    (bind acc (|| g1 gc) (car d) (gif gc (ev s (cadr d)) (hash-ref (S-env s1) (car d) (lambda () (ev s (cadr d))))))))
       (values s2 (|| g1 gc))]
      [(list 'emit p o a (list 'phase ph))
       (ev s a)
       (define pf (hash-ref (md-ports m) p))
       (define sup? (equal? (clause 'dry-run (cddr pf)) '(suppress)))
       (define ge (if sup? (&& g (! dry)) g))
       (values (struct-copy S (reach s g (cons 'emit p)) [emi (hash-update (S-emi s) p (lambda (o) (|| o ge)) #f)]) g)]
      [(list 'collect-errors v cs ...)
       (define checks (for/list ([y cs] #:when (and (pair? y) (eq? (car y) 'check))) (cddr y)))
       (define then (or (clause 'then cs) '()))
       (define-values (s1 errs)
         (for/fold ([s s] [errs '()]) ([ck checks])
           (define bx (box '()))
           (define-values (s2 _g2) (stmts ck s g (hash-set ctx 'check bx)))
           (values s2 (append errs (list (apply || (map car (unbox bx))))))))
       (define any (apply || errs))
       ;; the first erring check's tag (every check here fails with validation)
       (define s2 (end s1 (&& g any) (status-of 'validation) 'validation))
       (stmts then s2 (&& g (! any)) ctx)]
      [(list 'fail e _ ...) (failing s g e ctx)]
      [(list 'abort _ ...) (values (end s g 0 'abort) #f)]
      [(list 'respond n _ ...) (values (end s g n 'none) #f)]
      [_ (fail "no X1 meaning for the statement ~s" (if (pair? x) (car x) x))]))
  (define (branch s g cv ss ctx)
    (define-values (s1 g1) (stmts ss s (&& g cv) ctx))
    (values (scoped s s1) (|| (&& g (! cv)) g1)))
  ;; ---- DML (PG target): -> (values s g)
  (define (cell-errs tm cs vals)
    ;; per column: NOT NULL, int range / enum codes, a text cell's write error (fresh: too-long, bad-string)
    (for/list ([c (tmeta-cols tm)] [v vals])
      (define nn (if (tcol-nullable? c) #f (sql-null? v)))
      (define bad
        (cond [(tcol-enum c) (gif (sql-null? v) #f (! (apply || (for/list ([k (tcol-enum c)]) (= v k)))))]
              [(tcol-lo c) (gif (sql-null? v) #f (! (&& (<= (tcol-lo c) v) (<= v (tcol-hi c)))))]
              [(pair? (tcol-qtype c)) (if (x1d) (x1d-text-err tm c v) (let ([e (fresh-bool)]) (log! w (! e)) (gif (sql-null? v) #f e)))]
              [else #f]))
      (|| nn bad)))
  (define (dml-done s g v ok db1 ctr ctx more)
    ;; ok: the statement succeeded; db1: the database after it (its writes guarded by g ∧ ok)
    (define s1 (struct-copy S s [db db1] [ctr ctr]))
    (define gerr (&& g (! ok)))
    (match (clause 'on more)
      [(list (list 'sql-err _) arm ...)
       (define-values (s2 g2) (stmts arm s1 gerr ctx))
       (values s2 (|| (&& g ok) g2))]
      [#f (define caught (raise-err s1 gerr 'sql ctx))
          (unless caught
            (define r (fresh-vc (verify (assert (! gerr)))))
            (unless (unsat? r) (fail "a DML error with no on-arm outside a swallow")))
          (values (or caught s1) (&& g ok))]))
  (define (dml-insert s g v t cls ctx)
    (define tm (hash-ref tms t))
    (define given (for/list ([p (clause 'values cls)]) (cons (symbol->string (car p)) (ev s (cadr p)))))
    (define idc (tmeta-identity tm))
    (define n0 (hash-ref (S-ctr s) t 0))
    (define id (+ n0 1))
    (define vals (for/list ([c (tmeta-cols tm)])
                   (cond [(assoc (tcol-name c) given) (cdr (assoc (tcol-name c) given))]
                         [(equal? (tcol-name c) idc) id]
                         [else 'null])))
    (define new (srow #t vals))
    (define rows (hash-ref (S-db s) t))
    (define errs (cell-errs tm '() vals))
    (define dup
      (|| (if (pair? (tmeta-primary tm))
              (apply || (for/list ([r rows]) (&& (srow-live r) (apply && (for/list ([c (tmeta-primary tm)]) (vals= (cell r tm c) (cell new tm c)))))))
              #f)
          (apply || (for/list ([u (tmeta-unique tm)])
                      (match-define (list p _ cs) u)
                      (&& (hash-ref tparams p)
                          (apply || (for/list ([r rows])
                                      (&& (srow-live r)
                                          (apply && (for/list ([c cs])
                                                      (define x (cell r tm c)) (define y (cell new tm c))
                                                      (key-eq* w tm c x y)))))))))))
    (define fk-bad
      (apply || (for/list ([f (tmeta-fks tm)])
                  (match-define (list _ cs pt pcs) f)
                  (define ptm (hash-ref tms pt))
                  (&& (! (apply || (for/list ([c cs]) (sql-null? (cell new tm c)))))
                      (! (apply || (for/list ([p (hash-ref (S-db s) pt)])
                                     (&& (srow-live p) (apply && (for/list ([c cs] [pc pcs]) (vals= (cell new tm c) (cell p ptm pc))))))))))))
    (define ok (! (|| (apply || errs) dup fk-bad)))
    (define s0 (reach s g (cons 'insert v)))
    ;; the row slot exists in every path (live only under g ∧ ok), so the structure stays static
    (define db1 (hash-set (S-db s0) t (append rows (list (srow (&& g ok) vals)))))
    (define ctr (if idc (hash-set (S-ctr s) t (gif g (+ n0 1) n0)) (S-ctr s)))
    (define-values (s2 g2) (dml-done s0 g v ok db1 ctr ctx cls))
    (values (bind-rec s2 (&& g ok) v (list (cons 'affected 1) (cons 'last-id (if idc id 'null)))) g2))
  (define (dml-update s g v t cls ctx)
    (define tm (hash-ref tms t))
    (define rows (hash-ref (S-db s) t))
    (define where (car (clause 'where cls)))
    (define (wv r e)
      (match e
        [(list 'col c) (cell r tm (symbol->string c))]
        [(list 'arg x) (ev s x)]
        [_ (fail "WHERE operand ~s" e)]))
    (define sel (for/list ([r rows])
                  (&& (srow-live r)
                      (match where
                        [(list '= a b) (let ([x (wv r a)] [y (wv r b)]) (gif (|| (sql-null? x) (sql-null? y)) #f (= x y)))]
                        [_ (fail "WHERE ~s" where)]))))
    (define asg (for/list ([a (clause 'assign cls)]) (cons (symbol->string (car a)) (ev s (cadr a)))))
    (define news (for/list ([r rows])
                   (for/list ([c (tmeta-cols tm)] [x (srow-cells r)])
                     (cond [(assoc (tcol-name c) asg) (cdr (assoc (tcol-name c) asg))] [else x]))))
    (define errs (for/list ([r rows] [sl sel] [nv news]) (&& sl (apply || (cell-errs tm '() nv)))))
    (define ok (! (apply || errs)))
    (define db1 (hash-set (S-db s) t (for/list ([r rows] [sl sel] [nv news])
                                       (if (concrete-false? sl) r (srow (srow-live r) (gif (&& g ok sl) nv (srow-cells r)))))))
    (define-values (s2 g2) (dml-done (reach s g (cons 'update-present v)) g v ok db1 (S-ctr s) ctx cls))
    (values s2 g2))
  ;; inputs and the pipeline
  (define s0
    (for/fold ([s (S pre ctr0 '() (hash) 0 'none (hash) (hash))]) ([i (or (clause 'input op-cs) '())])
      (match-define (list x t _ ...) i)
      (define-values (q lo hi en) (dsl-col-info m (match t [(list 'option u) u] [_ t])))
      (define v (match q ["bool" (fresh-bool)] [_ (fresh-int)]))
      (when lo (dom! (&& (<= lo v) (<= v hi))) (log! w (&& (<= -1000 v) (<= v 1000))))
      (define cv (pin (list 'input x) (lambda () (nullable-cell w (pair? t) v))))
      ;; X1-OP: the pinned input lies in the input's domain
      (when (x1d)
        (when (and (not (pair? t)) (sql-null? cv)) (dom! #f))
        (when (and lo (exact-integer? cv)) (dom! (&& (<= lo cv) (<= cv hi)))))
      (var! w x cv (match q ["bool" 'bool] ["int" 'int] [_ 'text]))
      (hash-set! inputs x cv)
      (struct-copy S s [env (hash-set (S-env s) x cv)])))
  (define-values (s1 g1)
    (for/fold ([s s0] [g #t]) ([p (or (clause 'pipeline op-cs) '())])
      (match p
        [(list 'dry-run opts ...)
         (if (member '(outer-tx) opts)
             (values (struct-copy S s [stk (cons (cons (&& g dry) (S-db s)) (S-stk s))]) g)
             (values s g))]
        [(list step _ arms ...)
         (for/fold ([s s] [g g]) ([a arms] #:when (and (pair? a) (memq (car a) '(on-fail on-missing on-forbidden on-deny))))
           (define f (var! w (string->symbol (format "pipe-~a-~a" step (cadr a))) (pin (list 'pipe step (cadr a)) fresh-bool) 'bool))
           (log! w (! f))
           (values (end s (&& g f) (status-of (cadr a)) (cadr a)) (&& g (! f))))]
        [_ (values s g)])))
  (define-values (s2 g2) (stmts (or (clause 'body op-cs) '()) s1 g1 (hash)))
  ;; a dry outer transaction still open at a response was rolled back by `end`
  (values s2 g2 inputs dry))
(define (concrete? x) (not (or (term? x) (union? x))))
(define (concrete-false? x) (and (concrete? x) (eq? x #f)))
(define (concrete-true? x) (and (concrete? x) (eq? x #t)))
;; databases merged under a guard, table by table, row by row (a row missing on one side is dead
;; there), so the structure stays static and Rosette never builds a union of tables
(define (db-merge g a b)
  (cond [(concrete-true? g) a] [(concrete-false? g) b]
        [else
         (for/hash ([(t ra) (in-hash a)])
           (define rb (hash-ref b t))
           (define (pad rs other)
             (if (< (length rs) (length other)) (append rs (for/list ([r (drop other (length rs))]) (srow #f (srow-cells r)))) rs))
           (values t (for/list ([x (pad ra rb)] [y (pad rb ra)])
                       (srow (if g (srow-live x) (srow-live y))
                             (for/list ([c (srow-cells x)] [d (srow-cells y)]) (if g c d))))))]))
(define (scan-of sp) (match sp [(list "scan" t) t] [(? list?) (for/or ([x sp]) (and (pair? x) (scan-of x)))] [_ #f]))

;; ================================================================ claims
;; one reading, shared by X1 (symbolic) and X3 (concrete, over an L3 run): a view gives the op locals,
;; the rows of a table in a state, the key equality of a column, formatter calls, the response, what
;; was reached and emitted, and the tenant params. 3VL values are (t . f) pairs; a prop is a boolean.
(struct cview (lookup rows key= fmt lit status etag reached emitted tparam types qfns enum) #:transparent)
(define (claim-view m r)
  (define w (run-w r))
  (define tms (run-tms r))
  (define (rows t st)
    (define tm (hash-ref tms (symbol->string t)))
    (for/list ([x (hash-ref (if (eq? st 'pre) (run-pre r) (run-post r)) (symbol->string t))])
      (cons (srow-live x) (for/list ([c (tmeta-cols tm)] [v (srow-cells x)]) (cons (string->symbol (tcol-name c)) v)))))
  (define s (run-S r))
  (cview (lambda (x) (hash-ref (S-env s) x (lambda () (fail "claim: unbound ~a" x))))
         rows
         (lambda (t c a b) (parameterize ([current-qs (run-qs r)]) (key-eq w (hash-ref tms (symbol->string t)) (symbol->string c) a b)))
         (lambda (f vs) (uf-app (uf w f (length vs)) vs))
         (lambda (str) (lit w str))
         (S-st s) (lambda (e) (equal? (S-et s) e))
         (lambda (k) (hash-ref (S-rch s) k #f))
         (lambda (p) (hash-ref (S-emi s) p #f))
         (lambda (p) (hash-ref (run-tparams r) p (lambda () (fail "no tenant param ~a" p))))
         (md-types m) (md-qfns m) (lambda (t c) (enum-code m t c))))

;; X3 (G2S-DESIGN §4.2): one line per invariant over a concrete run, inv.shen's format:
;;   X3 <name> A=<T|F> [P=<T|F>] [C=<T|F> [W:<hole>=<T|F> ...]]
(define (x3-line inv v)
  (define (tf b) (if b "T" "F"))
  (define cs (cddr inv))
  (with-handlers ([exn:fail? (lambda (e) (format "X3 ~a ERROR" (cadr inv)))])
    (define a (claim-holds v (cons 'and (or (clause 'assume cs) '())) 'post))
    (define claim (car (clause 'claim cs)))
    (define ind (equal? (clause 'shape cs) '(inductive)))
    (string-append
     (format "X3 ~a A=~a" (cadr inv) (tf a))
     (cond
       [(not a) ""]
       [else
        (define p (if ind (claim-holds v claim 'pre) #t))
        (string-append
         (if ind (format " P=~a" (tf p)) "")
         (cond
           [(not p) ""]
           [else
            (define c (claim-holds v claim 'post))
            (string-append
             (format " C=~a" (tf c))
             (if c ""
                 (string-append*
                  (for/list ([w (match (clause 'expect cs) [(list (list 'counterexample ws ...)) ws] [_ '()])])
                    (format " W:~a=~a" (cadr w) (tf (claim-holds v (caddr w) 'post)))))))]))]))))
;; the invariants X3 reads for a variant: (about A), not of shape trace, in module order
(define (x3-invariants forms about)
  (for/list ([f forms] #:when (and (pair? f) (eq? (car f) 'invariant)
                                   (equal? (clause 'about (cddr f)) (list about))
                                   (not (equal? (clause 'shape (cddr f)) '(trace)))))
    f))
(define T3 (cons #t #f)) (define F3 (cons #f #t)) (define U3 (cons #f #f))
(define (k3 b) (cons b (! b)))
(define (and3 xs) (cons (apply && (map car xs)) (apply || (map cdr xs))))
(define (or3 xs) (cons (apply || (map car xs)) (apply && (map cdr xs))))

;; claim-holds: the prop `e` in view v, with `cur` the state an unannotated table reference reads
(define (claim-holds v e [cur 'post])
  (define (rowvar-cell rv x)
    (define-values (b fs) (split-dot x))
    (define r (and (pair? fs) (assq b rv)))
    (and r (let ([c (assq (string->symbol (car fs)) (cddr r))]) (if c (list (cadr r) (car fs) (cdr c)) (fail "claim: no column ~a" x)))))
  ;; values: -> value | 'null
  (define (val rv locals e)
    (match e
      [(? exact-integer? n) n]
      ['true #t] ['false #f]
      [(? string? x) ((cview-lit v) x)]
      [(list 'text _ ...) ((cview-lit v) (text-of e))]
      [(? symbol? x)
       (cond [(assq x locals) (cdr (assq x locals))]
             [(rowvar-cell rv x) (caddr (rowvar-cell rv x))]
             [(and (assq '%u rv) (assq x (cddr (assq '%u rv)))) (cdr (assq x (cddr (assq '%u rv))))]
             [else ((cview-lookup v) x)])]
      [(list 'ctor 'none) 'null]
      [(list 'ctor 'some x) (val rv locals x)]
      [(list 'enum t c) ((cview-enum v) t c)]
      [(list 'add a b) (let ([x (val rv locals a)] [y (val rv locals b)]) (if (|| (sql-null? x) (sql-null? y)) 'null (+ x y)))]
      [(list (? symbol? f) args ...) ((cview-fmt v) f (map (lambda (a) (val rv locals a)) args))]
      [_ (fail "claim: value ~s" e)]))
  ;; the column a value expression names, for its key: (table . col) | #f
  (define (col-of rv e)
    (and (symbol? e) (let ([c (rowvar-cell rv e)]) (and c (cons (car c) (string->symbol (cadr c)))))))
  (define (cmp rv locals o a b)
    (define x (val rv locals a)) (define y (val rv locals b))
    (define col (or (col-of rv a) (col-of rv b)))
    (if (|| (sql-null? x) (sql-null? y)) U3
        (k3 (case o
              [(=) (if col ((cview-key= v) (car col) (cdr col) x y) (equal? x y))]
              [(!=) (! (if col ((cview-key= v) (car col) (cdr col) x y) (equal? x y)))]
              [(<) (< x y)] [(<=) (<= x y)] [(>) (> x y)] [(>=) (>= x y)]))))
  ;; 3VL predicates
  (define (p3 rv locals e)
    (match e
      [(list 'and xs ...) (and3 (map (lambda (x) (p3 rv locals x)) xs))]
      [(list 'or xs ...) (or3 (map (lambda (x) (p3 rv locals x)) xs))]
      [(list 'not x) (let ([r (p3 rv locals x)]) (cons (cdr r) (car r)))]
      [(list (and o (or '= '!= '< '<= '> '>=)) a b) (cmp rv locals o a b)]
      [(list 'in x ys ...) (or3 (for/list ([y ys]) (cmp rv locals '= x y)))]
      [(list 'is-null x) (k3 (sql-null? (val rv locals x)))]
      [(list 'not-null x) (k3 (! (sql-null? (val rv locals x))))]
      [(? symbol? x) (let ([b (val rv locals x)]) (if (sql-null? b) U3 (k3 b)))]
      [(list (? symbol? f) args ...)
       #:when (hash-ref (cview-qfns v) f #f)
       (match-define (list 'qfn _ ps body) (hash-ref (cview-qfns v) f))
       (define-values (rv2 loc2)
         (for/fold ([rv2 '()] [loc '()]) ([p ps] [a args])
           (if (and (symbol? a) (assq a rv) (not (hash-ref (cview-types v) (cadr p) #f)) (not (memq (cadr p) '(bool boolean))))
               (values (cons (cons (car p) (cdr (assq a rv))) rv2) loc)
               (values rv2 (cons (cons (car p) (val rv locals a)) loc)))))
       (p3 (append rv2 rv) loc2 body)]
      [_ (k3 (prop rv locals e))]))
  ;; props
  (define (rows-of t st) ((cview-rows v) t st))
  ;; and / or / implies stop at a concrete F / T / F (X3's concrete reading, as inv.shen); over symbolic
  ;; values every operand is read
  (define (prop rv locals e)
    (match e
      [(list 'and xs ...) (let loop ([xs xs] [acc '()]) (if (null? xs) (apply && acc) (let ([b (prop rv locals (car xs))]) (if (concrete-false? b) #f (loop (cdr xs) (cons b acc))))))]
      [(list 'or xs ...) (let loop ([xs xs] [acc '()]) (if (null? xs) (apply || acc) (let ([b (prop rv locals (car xs))]) (if (concrete-true? b) #t (loop (cdr xs) (cons b acc))))))]
      [(list 'not x) (! (prop rv locals x))]
      [(list 'implies a b) (let ([x (prop rv locals a)]) (if (concrete-false? x) #t (=> x (prop rv locals b))))]
      [(list 'true? x) (car (p3 rv locals x))]
      [(list 'false? x) (cdr (p3 rv locals x))]
      [(list 'unknown? x) (let ([r (p3 rv locals x)]) (&& (! (car r)) (! (cdr r))))]
      [(list (and q (or 'forall-row 'exists-row)) r t st body)
       (define xs (for/list ([row (rows-of t st)])
                    (define b (prop (cons (list* r t (cdr row)) rv) locals body))
                    (if (eq? q 'forall-row) (=> (car row) b) (&& (car row) b))))
       (if (eq? q 'forall-row) (apply && xs) (apply || xs))]
      [(list 'unique t (list 'group g) (list 'key k) (list 'where p))
       (define rs (rows-of t cur))
       (define (in? row) (&& (car row) (car (p3 (list (list* '%u t (cdr row))) locals p))))
       (define (c row n) (cdr (assq n (cdr row))))
       (! (apply || (for*/list ([i (in-range (length rs))] [j (in-range i)])
                      (define a (list-ref rs i)) (define b (list-ref rs j))
                      (&& (in? a) (in? b)
                          (gif2 (|| (sql-null? (c a g)) (sql-null? (c b g)) (sql-null? (c a k)) (sql-null? (c b k))) #f
                                (&& (equal? (c a g) (c b g)) ((cview-key= v) t k (c a k) (c b k))))))))]
      [(list '= (list 'rows t s1) (list 'rows t2 s2))
       (unless (eq? t t2) (fail "claim: rows of two tables"))
       (define a (rows-of t s1)) (define b (rows-of t s2))
       ;; positional: equal live flags and, where live, equal cells (implies bag equality)
       (define n (max (length a) (length b)))
       (apply && (for/list ([i (in-range n)])
                   (define x (and (< i (length a)) (list-ref a i)))
                   (define y (and (< i (length b)) (list-ref b i)))
                   (cond [(and x y) (&& (<=> (car x) (car y)) (=> (car x) (apply && (for/list ([p (cdr x)] [q (cdr y)]) (vals= (cdr p) (cdr q))))))]
                         [x (! (car x))] [else (! (car y))])))]
      [(list 'responds n) (= (cview-status v) n)]
      [(list 'responds-error e) ((cview-etag v) e)]
      [(list 'reaches kind label) (let ([k ((cview-reached v) (cons kind label))]) (if k k #f))]
      [(list 'tenant-param p) ((cview-tparam v) p)]
      [(list (and o (or '= '!= '< '<= '> '>=)) a b) (car (cmp rv locals o a b))]
      [(list (or 'not-null 'is-null 'in) _ ...) (car (p3 rv locals e))]
      [_ (fail "claim: prop ~s" e)]))
  (prop '() '() e))

;; ================================================================ obligations
;; the constraints go to the solver one by one (no Rosette-level conjunction, whose simplifier is
;; quadratic in the conjuncts), flattened from nested lists and top-level &&
;; A sat answer reads back only the values of `want` (first-order constants), never the model's
;; uninterpreted-function tables (Rosette's model decoder inlines those as trees, exponential here).
(define current-want (make-parameter '()))
(define (sat-of . cs)
  (define flat (let fl ([x cs]) (cond [(list? x) (append-map fl x)] [(concrete-true? x) '()] [else (list x)])))
  (define sv (current-solver))
  (solver-clear sv)
  (solver-assert sv flat)
  (begin0 (bs:solver-check sv read-wanted) (solver-clear sv)))
(define (read-wanted server env)
  (define want (current-want))
  (parameterize ([current-readtable (make-readtable #f #\# #\a #f)])
    (match (server-read server (read))
      ['sat
       (define ids (for/list ([(decl id) (in-dict env)] #:when (and (memq decl want) (memq (term-type decl) (list integer? boolean?)))) (cons decl id)))
       (cond
         [(null? ids) (sat (hash))]
         [else
          (server-write server (printf/current-server "(get-value (~a))\n" (string-join (map (lambda (p) (symbol->string (cdr p))) ids) " ")))
          (define got (server-read server (read)))
          (define (num x) (match x [(? exact-integer? n) n] [(list '- n) (- n)] ['true #t] ['false #f]
                            [_ (fail "solver value ~s" x)]))
          (sat (for/hash ([p ids] [g got]) (values (car p) (num (cadr g)))))])]
      ['unsat (unsat)]
      [_ (unknown)])))

(define (inv-field inv k) (clause k (cddr inv)))
(define (about inv)
  (match (car (inv-field inv 'about))
    [(list 'op o) (values "as-is" #f)]
    [(list 'op o (list 'deviation d)) (values (symbol->string d) #f)]
    [(list 'ops _ ...) (values #f 'trace)]
    [x (values #f x)]))

;; an LR candidate from a module legacy row: (lr struct) or (cons 'excluded reason)
(define (legacy-contract m)
  (for/list ([f (md-legacy m)])
    (match f
      [(list 'legacy id t (list 'in c (list 'lits ns ...)) pol _ ...)
       (hasheq 'id (lr-name id) 'kind "row" 'table (symbol->string t) 'pred (list "in" (symbol->string c) ns)
               'policy (symbol->string pol) 'why (format "~a" id))]
      [(list 'legacy id _ ...) (cons 'excluded (format "~a: no Q-sym premise (only `in` over integer literals has one)" id))])))
(define (lr-name id) (string-upcase (symbol->string id)))

;; the premise of an LR in a run: every live pre row of its table satisfies its predicate (T)
(define (premise r l)
  (append* (for*/list ([i (lr-insts l)])
              (define tm (hash-ref (run-tms r) (lr-inst-table i)))
              (define p (premise-expr l (lr-inst-pred i)))
              (for/list ([row (hash-ref (run-pre r) (lr-inst-table i))])
                (=> (srow-live row) (pred-holds tm row p))))))
(define (pred-holds tm row p)
  (let go ([p p])
    (match p
      [(list 'or a b) (|| (go a) (go b))]
      [(list 'and a b) (&& (go a) (go b))]
      [(list 'not a) (! (go a))]
      [(list 'in c ns) (let ([x (cell row tm c)]) (gif2 (sql-null? x) #f (apply || (for/list ([n ns]) (= x n)))))]
      [(list 'is-null c) (sql-null? (cell row tm c))]
      [(list 'not-null c) (! (sql-null? (cell row tm c)))]
      [(list o c n) (let ([x (cell row tm c)]) (gif2 (sql-null? x) #f (case o [(<=) (<= x n)] [(>=) (>= x n)] [(=) (= x n)] [(!=) (! (= x n))])))])))

;; replay-exactness: a witness model the L3 loop can run as a concrete fixture (text functions are
;; the identity / never blank, small integers, no tenant param, no port or text-write failure)
(define (replayable r) (r:unbox (world-log (run-w r))))

(define (run-invariants src-bytes #:M [M 2] #:keys keys #:facts facts #:audits audits #:constraints? [cons? #t] #:drop-audit [drop '()]
                        #:only [only #f] #:provenance [prov 'dsl-read])
  (define m0 (load-variant src-bytes "as-is"))
  (define src-sha (md-sha m0))
  (define ir-sha (queries-sha (module-queries m0)))
  (define invs (filter (lambda (i) (or (not only) (member (symbol->string (cadr i)) only))) (md-invs m0)))
  ;; LR candidates
  (define contract (legacy-contract m0))
  (define rows (filter hash? contract))
  (define excluded (for/list ([c contract] #:unless (hash? c)) (cdr c)))
  (define dschema-bytes (file->bytes (R "lang" "shen" "kx" "l3" "c7-dschema.json")))
  (define-values (tis lrs) (load-legacy dschema-bytes (sha256-hex dschema-bytes) "tenant" (hasheq 'legacy rows)))
  ;; the generated PG constraints of the legacy rows (legacy.rkt), the schema-enforced leg's input
  (define constraints (if cons? (let-values ([(_sql cs) (render-pg-legacy tis lrs)]) cs) '()))
  ;; per tenant: LR id -> (count . dataset sha)
  (define tenant-audits
    (for/list ([a audits])
      (match-define (cons tenant dir) a)
      (define h (dataset-sha256 dir tis))
      (cons tenant (for/hash ([res (audit-dump tis lrs (read-dump-dir dir tis))] #:unless (member (lr-result-id res) drop))
                     (values (lr-result-id res) (cons (length (lr-result-violators res)) h))))))
  ;; the schema-fact inputs, by hash (not IR)
  (define input-shas
    (for/hasheq ([k '(keys facts dschema)] [f (list (R "lang" "shen" "kx" "l3" "c7-l3.json") (R "lang" "shen" "kx" "inv" "c7-facts.rktd")
                                                     (R "lang" "shen" "kx" "l3" "c7-dschema.json"))])
      (values k (sha256-hex (file->bytes f)))))
  (define runs (make-hash))
  (define (run-of variant)
    (hash-ref! runs variant (lambda () (sym-run (load-variant src-bytes variant) M keys facts))))
  (append*
   (for/list ([inv invs])
     (define id (symbol->string (cadr inv)))
     (define shape (car (inv-field inv 'shape)))
     (define-values (variant other) (about inv))
     (define base (hasheq 'id id 'source_sha256 src-sha 'inputs input-shas 'ir_sha256 ir-sha
                          'provenance (if (queries-from) (format "fixture:~a" (queries-from)) (symbol->string prov))
                          'variant (or variant "-")
                          'shape (symbol->string shape)
                          'bound (hasheq 'rows_per_table M)
                          'scope "one request; no environment outcome (deadlock, lock-wait-timeout, tx-lost); G2E: traces"
                          ;; the schema facts every X1 run rests on (premises, not IR; G2S-08′ review)
                          'schema_facts
                          (list (hasheq 'fact "primary keys, foreign keys, identity columns (wf in pre; DML enforcement)"
                                        'source "lang/shen/kx/l3/c7-l3.json keys" 'sha256 (hash-ref input-shas 'keys)
                                        'class "PG-enforced constraint")
                                (hasheq 'fact "UNIQUE issue(project_id, name) under name's collation key while has-issue-name-unique holds (wf in pre; INSERT enforcement)"
                                        'source "lang/shen/kx/inv/c7-facts.rktd" 'sha256 (hash-ref input-shas 'facts)
                                        'class "tenant-param index (DSL-KERNEL K4 probe)"))))
     (cond
       [(or (eq? shape 'trace) (eq? other 'trace))
        (list (hash-set* base 'level "UNKNOWN" 'kind "as-is" 'tenant "-" 'why "shape trace: multi-request, G2E" 'assumes '()
                         'final_run (hasheq 'assumes '() 'result "none")))]
       [(env-outcome-invariant? inv)
        (list (hash-set* base 'level "UNKNOWN" 'kind "as-is" 'tenant "-" 'assumes '()
                         'why "its claim or witnesses need environment outcomes (tx-lost, deadlock), which X1 and L3 do not model (G8, G2S-07)"
                         'final_run (hasheq 'assumes '() 'result "none")))]
       [else
        (define r (run-of variant))
        (define m (run-m r))
        (define v (claim-view m r))
        (define-values (assume neg wsym0 pre-claim)
          (parameterize ([safety (box '())])
            (define (ch e st) (typed (lambda () (claim-holds v e st))))
            (define assume (apply && (map (lambda (a) (ch a 'post)) (or (inv-field inv 'assume) '()))))
            (define claim (car (inv-field inv 'claim)))
            (define pre-c (if (eq? shape 'inductive) (ch claim 'pre) #t))
            (define neg (if (eq? shape 'inductive) (&& pre-c (! (ch claim 'post))) (! (ch claim 'post))))
            (define ws (match (car (inv-field inv 'expect))
                         ['pass '()] [(list 'counterexample xs ...) (for/list ([x xs]) (cons (cadr x) (ch (caddr x) 'post)))]))
            (safe! (list (run-dom r) (run-wf r)) id)
            (values assume neg ws pre-c)))
        (define witnesses wsym0)
        (define wsym wsym0)
        (define base-c (list (run-dom r) (run-wf r) assume neg))
        ;; non-vacuity: some run satisfies the antecedent (domain, wf, assume, and claim(pre) when inductive)
        (define ante (sat? (sat-of (run-dom r) (run-wf r) assume (if (eq? shape 'inductive) pre-claim #t))))
        (define leg1 (if (null? wsym) base-c (list base-c (! (apply || (map cdr wsym))))))
        (define (valid? S) (define res (sat-of leg1 (map (lambda (l) (premise r l)) S)))
          (cond [(unsat? res) 'valid] [(sat? res) 'invalid] [else 'unknown]))
        ;; cumulative minimisation over the module's legacy rows, then one run with exactly the cited set
        (define full (valid? lrs))
        (define cited (and (eq? full 'valid)
                           (for/fold ([kept lrs]) ([a lrs]) (let ([fewer (remove a kept)]) (if (eq? (valid? fewer) 'valid) fewer kept)))))
        (define final (if cited (valid? cited) full))
        ;; witnesses: each ¬claim ∧ wᵢ sat under the cited premises, replayable
        (define wres
          (for/list ([x wsym])
            (define res (parameterize ([current-want (model-consts r)])
                          (sat-of base-c (cdr x) (map (lambda (l) (premise r l)) (or cited '())) (replayable r))))
            (list (car x) (sat? res) (and (sat? res) (decode-model r res)))))
        (define all-w (andmap cadr wres))
        (define kinds (if (null? (or cited '())) '("as-is") '("as-is" "target")))
        (for*/list ([kind kinds]
                    [ta (if (null? (or cited '())) '(("-" . #f)) (append tenant-audits '(("-" . #f))))]
                    #:unless (and (equal? kind "target") (not (equal? (car ta) "-"))))
          (define o (obl id kind #f '() (hash) #f M (map lr-id lrs)))
          (define assumes
            (for/list ([l (or cited '())])
              (hasheq 'id (lr-id l) 'class "in-sql"
                      'evidence (evidence-of l o 'in-sql (for/list ([c constraints]) c) (cdr ta) "fixture" (car ta)))))
          (define unknown? (for/or ([a assumes]) (equal? (hash-ref (hash-ref a 'evidence) 'status) "UNKNOWN")))
          (define level
            (cond [(not ante) "RED"]
                  [(eq? final 'unknown) "UNKNOWN"]
                  [(eq? final 'invalid) "FAIL"]
                  [(null? witnesses) (if unknown? "UNKNOWN" "PASS-bounded")]
                  [(not all-w) "RED"]
                  [unknown? "UNKNOWN"]
                  [else "EXPECTED-FAIL"]))
          (hash-set* base 'kind kind 'tenant (car ta) 'level level
                     'candidates (map lr-id lrs) 'excluded excluded 'antecedent (if ante "sat" "UNSAT (vacuous)")
                     'assumes assumes
                     'final_run (hasheq 'assumes (map lr-id (or cited '())) 'result (case final [(valid) "unsat"] [(invalid) "sat"] [else "unknown"]))
                     'witnesses (for/list ([x wres]) (hasheq 'hole (symbol->string (car x)) 'sat (cadr x) 'model (or (caddr x) 'null)))))]))))

(define (env-outcome-invariant? inv)
  (define (mentions? x) (cond [(pair? x) (ormap mentions? x)] [else (memq x '(lh-wh-swallowed-deadlock server-error wp emit))]))
  (or (mentions? (inv-field inv 'expect)) (mentions? (inv-field inv 'assume)) (mentions? (inv-field inv 'claim))
      (let-values ([(variant _o) (about inv)]) (equal? variant "dev-wh-deadlock"))))

;; a model -> the concrete values of the run's free variables and pre rows
(define (model-consts r)
  (symbolics (list (for/list ([(t rs) (in-hash (run-pre r))]) (for/list ([x rs]) (cons (srow-live x) (srow-cells x))))
                   (map cdr (hash-values (world-vars (run-w r))))
                   (hash-values (world-lits (run-w r))))))
(define (decode-model r res)
  (define sol (complete-solution res (model-consts r)))
  (define (cv x) (let ([y (evaluate x sol)]) (cond [(eq? y 'null) 'null] [(boolean? y) y] [(integer? y) y] [else (format "~a" y)])))
  (hasheq 'pre (for/hasheq ([(t rs) (in-hash (run-pre r))])
                 (values (string->symbol t)
                         (for/list ([x rs] #:when (evaluate (srow-live x) sol)) (map cv (srow-cells x)))))
          'vars (for/hasheq ([(n kx) (in-hash (world-vars (run-w r)))])
                  (define x (cdr kx))
                  (values n (list (symbol->string (or (car kx) 'int)) (if (pair? x) (list (cv (car x)) (cv (cdr x))) (cv x)))))
          'lits (for/hasheq ([(str x) (in-hash (world-lits (run-w r)))]) (values (string->symbol str) (cv x)))))

;; the sha256 of a module's queries' Q-IR (name order)
(define (queries-sha qs)
  (sha256-hex (string->bytes/utf-8 (jsexpr->string (for/list ([n (sort (hash-keys qs) symbol<?)]) (hash-ref qs n))))))
(define (dsl-ir-sha bs) (parameterize ([queries-from #f]) (queries-sha (module-queries (load-variant bs "as-is")))))
;; NONDSL-1: an entry whose IR did not come from dsl-read of the pinned source is red
(define (check-provenance e src-sha [ir-sha #f])
  ;; data first: the queries' Q-IR the entry was discharged over must be dsl-read's elaboration of the
  ;; pinned source (a label alone proves nothing)
  (when (and ir-sha (not (equal? (hash-ref e 'ir_sha256 #f) ir-sha)))
    (fail "~a: IR sha256 ~a is not that of dsl-read's elaboration of the pinned source (~a)" (hash-ref e 'id) (hash-ref e 'ir_sha256 #f) ir-sha))
  (unless (equal? (hash-ref e 'provenance #f) "dsl-read")
    (fail "~a: IR provenance ~a, not dsl-read (G2S-R4)" (hash-ref e 'id) (hash-ref e 'provenance #f)))
  (unless (equal? (hash-ref e 'source_sha256 #f) src-sha)
    (fail "~a: source sha256 ~a is not the pinned ~a" (hash-ref e 'id) (hash-ref e 'source_sha256 #f) src-sha))
  #t)

;; ================================================================ X1-OP
;; One L3 case through sym-run / run-op with every draw pinned (see `xd`), against the loop's outcome.
;;   c       hasheq: dry (0|1), fail (#f | (pipe STEP ERR) | (port V)), lock (1|0|null), inputs and
;;           answers ((name value) ...), db (table -> rows, loop values), counters (table -> n), tparam
;;   expect  hasheq: status, etag (an http-error, or none for a status / abort response), post
;;           (table -> rows), counters, dml ((kind . var) ... reached), emits (ports emitted)
;;   procs   hasheq: trim, blank?, today-of (string -> value), fmt (name args -> string), text-err
;;           (table col string -> bool): the loop's own functions
;; -> (list 'equal) | (list 'DIFFERENT what)
;; A run-op response tag that names no http-error of the module (port-failure, abort: no claim can
;; name it) reads as `none`, the loop's tag for a status response.
(define x1-op-modules (make-hash))
(define (x1-op-check bs variant keys facts c expect procs)
  (define m (hash-ref! x1-op-modules variant (lambda () (load-variant bs variant))))
  (define (alist-ref xs k what) (let ([p (assq k xs)]) (if p (cadr p) (fail "x1-op: the case has no ~a ~a" what k))))
  (define (pins name)
    (match name
      [(list 'input x) (xd-val (alist-ref (hash-ref c 'inputs) x "input"))]
      [(list 'answer v) (xd-val (alist-ref (hash-ref c 'answers) v "answer"))]
      ['dry (= (hash-ref c 'dry) 1)]
      [(list 'lock _) (let ([l (hash-ref c 'lock)]) (if (eq? l 'null) (cons #t 0) (cons #f l)))]
      [(list 'pfail v) (equal? (hash-ref c 'fail) (list 'port v))]
      [(list 'pipe st e) (equal? (hash-ref c 'fail) (list 'pipe st e))]
      [(list 'tparam _) (hash-ref c 'tparam #f)]
      [_ (fail "x1-op: no pin for ~s" name)]))
  (define x (xd pins (make-hash) (make-hash) (hash-ref c 'db) (hash-ref c 'counters) (hash-ref procs 'text-err) procs))
  (with-handlers ([exn:fail? (lambda (e) (list 'DIFFERENT (format "run-op raised: ~a" (car (string-split (exn-message e) "\n")))))])
    (parameterize ([x1d x])
      (define r (sym-run m 3 keys facts))
      (define s (run-S r))
      (define (cell= v e)
        (cond [(eq? e 'null) (sql-null? v)]
              [(boolean? e) (gif (sql-null? v) #f (<=> v e))]
              [else (gif (sql-null? v) #f (= v (xd-val e)))]))
      ;; the live slots, in order, are exactly the loop's rows
      (define (rows= slots rows)
        (define n (length rows))
        (define-values (conj _k)
          (for/fold ([conj '()] [k 0]) ([sl slots])
            (define l (srow-live sl))
            (values (cons (apply && (for/list ([p (in-range n)])
                                      (=> (&& l (= k p)) (apply && (for/list ([v (srow-cells sl)] [e (list-ref rows p)]) (cell= v e))))))
                          (cons (=> l (< k n)) conj))
                    (+ k (if l 1 0)))))
        (apply && (= _k n) conj))
      (define et (S-et s))
      (define e (hash-ref expect 'etag))
      (define (lifted th)
        (define res (with-vc vc-true (th)))
        (when (failed? res) (raise (result-value res)))
        (result-value res))
      (define comps
        (lifted
         (lambda ()
           (append
            (list (cons "status" (= (S-st s) (hash-ref expect 'status)))
                  (cons "etag" (if (eq? e 'none)
                                   (apply || (for/list ([t (cons 'none (filter (lambda (t) (not (hash-ref (md-errors m) t #f))) '(port-failure abort)))]) (equal? et t)))
                                   (equal? et e))))
            (for/list ([(t sl) (in-hash (run-post r))])
              (cons (format "rows ~a" t) (rows= sl (hash-ref (hash-ref expect 'post) t '()))))
            (for/list ([(t n) (in-hash (S-ctr s))])
              (cons (format "counter ~a" t) (= n (hash-ref (hash-ref expect 'counters) t (lambda () (fail "x1-op: the loop has no counter of ~a" t))))))
            (for/list ([k (remove-duplicates (append (for/list ([k (hash-keys (S-rch s))] #:when (memq (car k) '(insert update-present))) k)
                                                     (hash-ref expect 'dml)))])
              (cons (format "reached ~a ~a" (car k) (cdr k)) (<=> (hash-ref (S-rch s) k #f) (and (member k (hash-ref expect 'dml)) #t))))
            (for/list ([p (remove-duplicates (append (hash-keys (S-emi s)) (hash-ref expect 'emits)))])
              (cons (format "emitted ~a" p) (<=> (hash-ref (S-emi s) p #f) (and (memq p (hash-ref expect 'emits)) #t))))))))
      ;; the domain only: wf is X1's assumption on pre (PG-enforced keys), which the synthetic seed
      ;; need not meet (its issue_followers row (7, 9) has no issue 7); run-op's steps do not read it
      (define base (list (run-dom r)))
      (cond
        [(not (sat? (sat-of base))) (list 'DIFFERENT "the case lies outside run-op's domain")]
        [(unsat? (sat-of base (! (apply && (map cdr comps))))) (list 'equal)]
        [else (list 'DIFFERENT (string-join (for/list ([cp comps] #:unless (unsat? (sat-of base (! (cdr cp))))) (car cp)) ", "))]))))

;; ================================================================ CLI
(module+ main
  (error-print-context-length 60)
  (define args (vector->list (current-command-line-arguments)))
  (define (keys-of) (hash-ref (call-with-input-file (R "lang" "shen" "kx" "l3" "c7-l3.json") read-json) 'keys))
  (define (facts-of) (call-with-input-file (R "lang" "shen" "kx" "inv" "c7-facts.rktd") read))
  (match args
    [(list "x2" src twins)
     (define m (load-variant (file->bytes src) "as-is"))
     (define rs (sort (x2-compare m twins) symbol<? #:key car))
     (for ([r rs]) (printf "X2 ~a ~a\n" (car r) (if (cadr r) "equal" "DIFFERENT")))
     (unless (andmap cadr rs) (exit 1))]
    [(list* "run" src out opts)
     (define drop '())
     (define-values (audits cons? only M)
       (let loop ([o opts] [au '()] [c #t] [on #f] [M 2])
         (match o
           ['() (values (reverse au) c on M)]
           [(list* "--audit" t d rest) (loop rest (cons (cons t d) au) c on M)]
           [(list* "--drop-audit" id rest) (set! drop (cons id drop)) (loop rest au c on M)]
           [(list* "--no-constraints" rest) (loop rest au #f on M)]
           [(list* "--only" n rest) (loop rest au c (cons n (or on '())) M)]
           [(list* "-M" n rest) (loop rest au c on (string->number n))]
           [(list* "--queries-from" f rest) (queries-from f) (loop rest au c on M)]
           [_ (fail "usage: run SRC OUT [--audit TENANT DIR]... [--no-constraints] [--only ID]... [-M N]")])))
     (define bs (file->bytes src))
     (define es (run-invariants bs #:M M #:keys (keys-of) #:facts (facts-of) #:audits audits #:constraints? cons? #:only only #:drop-audit drop))
     (define red '())
     (for ([e es])
       (with-handlers ([exn:fail? (lambda (x) (set! red (cons (format "~a: ~a" (hash-ref e 'id) (exn-message x)) red)))])
         (check-provenance e (sha256-hex bs) (dsl-ir-sha bs))
         (when (equal? (hash-ref e 'level) "RED")
           (fail "red: ~a" (if (equal? (hash-ref e 'antecedent "sat") "sat") "an expected witness is unsat (the hole vanished)" "a vacuous antecedent")))
         (check-obligation-entry e))
       (printf "INV ~a ~a ~a ~a level=~a cited=~a witnesses=~a source=~a\n"
               (hash-ref e 'id) (hash-ref e 'variant) (hash-ref e 'kind) (hash-ref e 'tenant) (hash-ref e 'level)
               (string-join (hash-ref (hash-ref e 'final_run) 'assumes) ",")
               (string-join (for/list ([x (hash-ref e 'witnesses '())]) (format "~a:~a" (hash-ref x 'hole) (if (hash-ref x 'sat) "sat" "UNSAT"))) ",")
               (hash-ref e 'source_sha256))
       (for ([a (hash-ref e 'assumes)]) (printf "INV-ASSUME ~a ~a ~a ~a\n" (hash-ref e 'id) (hash-ref e 'tenant) (hash-ref a 'id) (hash-ref (hash-ref a 'evidence) 'status))))
     (call-with-output-file out #:exists 'replace (lambda (p) (write-json (hasheq 'obligations es) p) (newline p)))
     (for ([x (reverse red)]) (printf "RED ~a\n" x))
     (unless (null? red) (exit 1))]
    [_ (fail "usage: x2 SRC TWINS | run SRC OUT ...")]))

(module+ test
  (require rackunit)
  (define bs (file->bytes (R "specs" "c7-shaped.g2s.shen")))
  (define m (load-variant bs "as-is"))
  ;; X2: every elaborated query equals its L2-validated twin; a dropped conjunct would not
  (check-true (andmap cadr (x2-compare m (R "lang" "shen" "kx" "l2" "c7-queries.json"))))
  (check-equal? (list-ref (hash-ref (elab-query m (hash-ref (md-queries m) 'q-max-pseq-visible)) 'spec) 3)
                '(("m" ("max" "proj_seq_num"))))
  ;; X1 at M=2 on n1 and n3: PASS-bounded; EXPECTED-FAIL as a target claim with LR-11 cited, UNKNOWN as-is
  (define keys (hash-ref (call-with-input-file (R "lang" "shen" "kx" "l3" "c7-l3.json") read-json) 'keys))
  (define facts (call-with-input-file (R "lang" "shen" "kx" "inv" "c7-facts.rktd") read))
  (define es (run-invariants bs #:M 2 #:keys keys #:facts facts #:audits '() #:only '("n1-fresh-visible" "n3-proj-seq-unique-naive")))
  (define (lv id kind) (for/first ([e es] #:when (and (equal? (hash-ref e 'id) id) (equal? (hash-ref e 'kind) kind))) (hash-ref e 'level)))
  (check-equal? (lv "n1-fresh-visible" "as-is") "PASS-bounded")
  (check-equal? (lv "n3-proj-seq-unique-naive" "target") "EXPECTED-FAIL")
  (check-equal? (lv "n3-proj-seq-unique-naive" "as-is") "UNKNOWN")
  (for ([e es]) (check-true (check-provenance e (sha256-hex bs))) (check-true (check-obligation-entry e)))
  ;; NONDSL-1: an entry whose IR came from elsewhere, or from other bytes, is red
  (check-exn #rx"provenance" (lambda () (check-provenance (hash-set (car es) 'provenance "fixture:x") (sha256-hex bs))))
  (check-exn #rx"not the pinned" (lambda () (check-provenance (car es) (sha256-hex #"other"))))
  (check-true (check-provenance (car es) (sha256-hex bs) (dsl-ir-sha bs)))
  (check-exn #rx"IR sha256" (lambda () (check-provenance (hash-set (car es) 'ir_sha256 "0") (sha256-hex bs) (dsl-ir-sha bs))))
  ;; the claim reading over a concrete view (X3's Racket side)
  (define (view rows-pre rows-post)
    (define cols '(project_id proj_seq_num state))
    (define (rs xs) (for/list ([x xs]) (cons #t (map cons cols x))))
    (cview (lambda (x) (case x [(pseq) 3] [else (error 'view "unbound ~a" x)]))
           (lambda (t st) (rs (if (eq? st 'pre) rows-pre rows-post)))
           (lambda (t c a b) (equal? a b)) (lambda (f vs) (error 'view "fmt")) (lambda (s) s)
           201 (lambda (e) #f) (lambda (k) #f) (lambda (p) #f) (lambda (p) #f)
           (md-types m) (md-qfns m) (lambda (t c) (enum-code m t c))))
  (define uniq '(unique issue (group project_id) (key proj_seq_num) (where (not-null proj_seq_num))))
  (check-true (claim-holds (view '((1 1 1) (1 2 1)) '((1 1 1) (1 2 1))) uniq))
  (check-false (claim-holds (view '((1 1 1)) '((1 1 1) (1 1 -1))) uniq))
  (check-true (claim-holds (view '((1 1 1) (1 null 1)) '((1 null 1) (1 null 1))) uniq))
  (check-true (claim-holds (view '((1 1 1)) '()) '(implies (responds 400) (responds 500))))
  (check-false (claim-holds (view '((1 1 1)) '()) '(forall-row r issue pre (true? (< r.proj_seq_num 1)))))
  (check-true (claim-holds (view '((1 1 1)) '()) '(exists-row r issue pre (and (= r.state (enum row-state active)) (true? (< r.proj_seq_num pseq)))))))
