#lang rosette
;; effect-sig (G2-29; G2-DESIGN §5.1-5.3, Critic C10/C11, rev2 A3/A4, G2S-DAG G2-29 row).
;; Support class: it type-checks the signature's effect ports; it interprets nothing
;; (G2E interprets and lowers effects). Four parts:
;;  - check-port-records: every port record of signature.effects.ports (kir-sig fixes
;;    the closed key set and unique names; this module judges the values);
;;  - check-ports!: kir-verify calls it right after the contract rules, with the
;;    parsed signature: the records, plus the declarations the obligations need;
;;  - effect-obligations: kir-verify calls it once per row, after the row's O/E words,
;;    like kir-contracts' contract-obligations: every proposition goes to the caller's
;;    `oblige` (dry-run suppression, project scope);
;;  - check-locks and sir->ports: the GET_LOCK name family records of the sample
;;    fixture, and the S-IR (dsl-read) port and lock-decl forms as the same records.
;;
;; Port record rules (fail closed; stage "effects"):
;;  - required: name kind ops sync phase failure dry_run scope_key model verify (EM-06:
;;    sync); `delivery` is also required on the request kinds append, enqueue, http_out
;;    and consume_decide (EM-08; DSL-KERNEL K6, construct table port:delivery);
;;  - ops: unique names, each {op, in, out, max_per_step?, codec?};
;;  - EM-09 (A3, C10): consume_decide is an ordered Port Req/Resp, never an input word,
;;    so each of its ops declares max_per_step;
;;  - EM-03 (kind rule 7): an append/enqueue/http_out op that is not a request slot
;;    (no max_per_step) has no result (out unit), so nothing of it can feed a guard;
;;  - kind permits phase: the kinds whose results feed guards (control_read,
;;    memo_read, consume_decide) are not at post_commit, post_handler or worker;
;;  - legacy_phase: one phase, not already in `phase` (a non-empty phase is required);
;;  - failure: propagate{status} fail_open{value} default{value} degrade_to{src}
;;    swallow retry{max,then}; a fail_open/default value type-checks against every
;;    op's `out` (EM-02);
;;  - requires_sweeper: boolean; true when an enqueue with swallow has post_commit in
;;    phase;
;;  - idempotency: "none" or {key, window_s} (consumer-side dedupe within the window, A4);
;;  - dry_run: suppress or execute; simulate is not admitted until defined (A4); execute
;;    with a post_commit-only phase set is contradictory (EM-10);
;;  - scope_key, memo/staleness, model, verify, domain, delivery, crash_points: their
;;    L§6/A4 vocabularies.
;; Signature rules (check-ports!), for a port with request slots:
;;  - dry_run suppress: the signature declares the input word `dry` (0..1), and every
;;    row obliges dry = 1 => each slot tag = none (rule "dry-run"; EM-05);
;;  - scope_key with project: the signature declares the context input `project`, every
;;    slot payload has a one-word `project` field, and every row obliges tag = some =>
;;    payload.project = project (rule "scope"; EM-04). `tenant` is the database: one
;;    machine per tenant database (G2-27 multi-DB), so it adds no word.
(require racket/match racket/list racket/string "kir-sig.rkt" "diagnostics.rkt")
(provide check-port-records check-ports! effect-obligations check-locks sir->ports
         request-kinds)

(define (fail rule fmt . args)
  (parameterize ([current-stage "effects"] [current-rule rule])
    (raise-diagnostic (apply format fmt args))))

(define kinds '("control_read" "consume_decide" "memo_read" "append" "enqueue" "http_out"
                "data_read" "local_compute" "platform"))
(define request-kinds '("append" "enqueue" "http_out" "consume_decide"))
(define guard-kinds '("control_read" "memo_read" "consume_decide"))
(define phases '("pre_tx" "in_tx" "post_commit" "post_handler" "in_handler" "worker"))
(define required '(name kind ops sync phase failure dry_run scope_key model verify))
(define scopes '("tenant" "project" "oauth_client" "company_day"))
(define models '("flag_valuation" "token_bucket" "counter_map" "append_log" "delayed_fifo"
                 "scripted_http" "kv_with_ttl" "scripted_fanout"))
(define deliveries '("at_most_once" "at_least_once" "best_effort"))

(define (pos-int? x) (and (exact-positive-integer? x) (< x (expt 2 62))))
(define (ident? x) (and (string? x) (regexp-match? #px"^[a-z][a-z0-9_]*$" x) (not (string-contains? x "__"))))
(define (set-of? xs ok?) (and (list? xs) (pair? xs) (andmap ok? xs) (not (check-duplicates xs))))
(define (one-of xs) (lambda (x) (and (member x xs) #t)))
(define (keys-ok? h req opt)
  (and (hash? h) (for/and ([k req]) (hash-has-key? h k))
       (for/and ([k (hash-keys h)]) (or (memq k req) (memq k opt)))))

;; Does value v (a jsexpr) inhabit type t? Fail closed on any type it cannot judge.
(define (value-ok? types t v [seen '()])
  (cond
    [(member t '("bool" "boolean")) (boolean? v)]
    [(equal? t "unit") (eq? v 'null)]
    [(string? t) (define u (hash-ref types (string->symbol t) #f))
                 (and u (not (member t seen)) (value-ok? types u v (cons t seen)))]
    [(not (hash? t)) #f]
    [(hash-has-key? t 'newtype) (value-ok? types (hash-ref t 'of #f) v seen)]
    [(hash-has-key? t 'int)
     (define b (hash-ref t 'int))
     (and (exact-integer? v) (hash? b) (memv (hash-ref b 'bits #f) '(8 16 24 32 64))
          (let* ([bits (hash-ref b 'bits)] [signed (eq? (hash-ref b 'signed #f) #t)]
                 [lo (if signed (- (expt 2 (sub1 bits))) 0)] [hi (sub1 (expt 2 (if signed (sub1 bits) bits)))])
            (<= (max lo (hash-ref t 'min lo)) v (min hi (hash-ref t 'max hi)))))]
    [(hash-has-key? t 'bool) (boolean? v)]
    [(hash-has-key? t 'enum) (and (string? v) (list? (hash-ref t 'enum))
                                  (for/or ([e (hash-ref t 'enum)]) (and (pair? e) (equal? (car e) v))))]
    [(hash-has-key? t 'option) (or (eq? v 'null) (value-ok? types (hash-ref t 'option) v seen))]
    [(hash-has-key? t 'record)
     (define fs (hash-ref t 'record))
     (and (hash? v) (list? fs) (= (hash-count v) (length fs))
          (for/and ([f fs])
            (match f
              [(list (? string? n) ft nl)
               (define x (hash-ref v (string->symbol n) (lambda () (void))))
               (and (not (void? x)) (or (and (equal? nl "nullable") (eq? x 'null)) (value-ok? types ft x seen)))]
              [_ #f])))]
    [else #f]))

(define (check-failure types where f outs [retry-ok #t])
  (define pol (and (hash? f) (hash-ref f 'policy #f)))
  (define (shape req) (unless (keys-ok? f (cons 'policy req) '()) (fail "port-field" "~a.failure ~s: bad keys" where f)))
  (case pol
    [("propagate") (shape '(status))
                   (unless (and (exact-integer? (hash-ref f 'status)) (<= 100 (hash-ref f 'status) 599))
                     (fail "port-field" "~a.failure: propagate needs an HTTP status" where))]
    [("fail_open" "default")
     (shape '(value))
     ;; EM-02: the value the op sees on failure type-checks against every op's out.
     (for ([t outs])
       (unless (value-ok? types t (hash-ref f 'value))
         (fail "port-failure" "~a.failure: ~a value ~s does not have type ~s (EM-02)" where pol (hash-ref f 'value) t)))]
    [("degrade_to") (shape '(src)) (unless (ident? (hash-ref f 'src)) (fail "port-field" "~a.failure: degrade_to needs a source" where))]
    [("swallow") (shape '())]
    [("retry") (shape '(max then))
               (unless (and retry-ok (pos-int? (hash-ref f 'max))) (fail "port-field" "~a.failure: bad retry" where))
               (check-failure types where (hash-ref f 'then) outs #f)]
    [else (fail "port-field" "~a.failure: unknown policy ~s" where f)]))

(define (check-port types h)
  (define name (and (hash? h) (hash-ref h 'name #f)))
  (define where (format "port ~a" name))
  (unless (and (hash? h) (ident? name)) (fail "port-field" "a port needs an identifier name: ~s" h))
  (for ([k required]) (unless (hash-has-key? h k) (fail "port-field" "~a: missing field ~a (EM-06 for sync)" where k)))
  (define (field k ok? [what ""])
    (when (hash-has-key? h k)
      (unless (ok? (hash-ref h k)) (fail "port-field" "~a: bad ~a ~s ~a" where k (hash-ref h k) what))))
  (define kind (hash-ref h 'kind))
  (field 'kind (one-of kinds))
  (field 'sync (one-of '("sync" "async")))
  ;; EM-08: delivery on every request kind.
  (when (and (member kind request-kinds) (not (hash-has-key? h 'delivery)))
    (fail "port-delivery" "~a: kind ~a needs delivery (EM-08)" where kind))
  (field 'delivery (one-of deliveries))
  (field 'crash_points (lambda (x) (set-of? x ident?)))
  ;; ops
  (define ops (hash-ref h 'ops))
  (unless (and (list? ops) (pair? ops)
               (for/and ([o ops]) (and (keys-ok? o '(op in out) '(max_per_step codec)) (ident? (hash-ref o 'op))
                                       (for/and ([k '(in out)]) (let ([t (hash-ref o k)]) (or (string? t) (hash? t))))))
               (not (check-duplicates (map (lambda (o) (hash-ref o 'op)) ops))))
    (fail "port-field" "~a: ops must be unique {op, in, out, max_per_step?, codec?} records" where))
  (for ([o ops] #:when (hash-has-key? o 'max_per_step))
    (unless (and (pos-int? (hash-ref o 'max_per_step)) (<= (hash-ref o 'max_per_step) 64))
      (fail "port-field" "~a: max_per_step must be in 1..64" where)))
  ;; EM-09: consume_decide only as an ordered Port Req/Resp.
  (when (equal? kind "consume_decide")
    (for ([o ops] #:unless (hash-has-key? o 'max_per_step))
      (fail "port-kind" "~a: consume_decide op ~a used as an input word; it is a Port Req/Resp (EM-09)" where (hash-ref o 'op))))
  ;; EM-03: an append/enqueue/http_out result never feeds a guard.
  (when (member kind '("append" "enqueue" "http_out"))
    (for ([o ops] #:unless (or (hash-has-key? o 'max_per_step) (equal? (hash-ref o 'out) "unit")))
      (fail "port-kind" "~a: ~a op ~a read as an input word with a result (EM-03)" where kind (hash-ref o 'op))))
  ;; phases
  (define phase (hash-ref h 'phase))
  (unless (set-of? phase (one-of phases)) (fail "port-field" "~a: phase must be a non-empty set of ~a" where phases))
  (when (member kind guard-kinds)
    (for ([p phase] #:when (member p '("post_commit" "post_handler" "worker")))
      (fail "port-kind" "~a: a ~a result feeds guards and cannot be at ~a" where kind p)))
  (when (hash-has-key? h 'legacy_phase)
    (define lp (hash-ref h 'legacy_phase))
    (unless (and (member lp phases) (not (member lp phase)))
      (fail "port-field" "~a: legacy_phase ~s must be one phase outside phase ~a" where lp phase)))
  ;; failure
  (check-failure types where (hash-ref h 'failure) (map (lambda (o) (hash-ref o 'out)) ops))
  (field 'requires_sweeper boolean?)
  (when (and (equal? kind "enqueue") (equal? (hash-ref (hash-ref h 'failure) 'policy) "swallow")
             (member "post_commit" phase) (not (eq? (hash-ref h 'requires_sweeper #f) #t)))
    (fail "port-sweeper" "~a: an enqueue with swallow at post_commit needs requires_sweeper true" where))
  (field 'idempotency (lambda (x) (or (equal? x "none")
                                      (and (keys-ok? x '(key window_s) '()) (ident? (hash-ref x 'key)) (pos-int? (hash-ref x 'window_s))))))
  ;; dry_run
  (define dry (hash-ref h 'dry_run))
  (when (equal? dry "simulate") (fail "port-dry-run" "~a: dry_run simulate is not admitted until defined (A4)" where))
  (field 'dry_run (one-of '("suppress" "execute")))
  ;; EM-10: execute with a post_commit-only phase set is contradictory (dry-run drops it).
  (when (and (equal? dry "execute") (equal? phase '("post_commit")))
    (fail "port-dry-run" "~a: dry_run execute with a post_commit-only phase (EM-10)" where))
  (field 'scope_key (lambda (x) (or (and (member x scopes) #t) (set-of? x (one-of scopes)))))
  (define (memo? x) (or (equal? x "per_request") (and (keys-ok? x '(ttl_s) '()) (pos-int? (hash-ref x 'ttl_s)))))
  (field 'memo memo?)
  (field 'staleness memo?)
  (field 'model (one-of models))
  (field 'verify (lambda (x) (or (equal? x "forall_valuations") (and (keys-ok? x '(bounded) '()) (pos-int? (hash-ref x 'bounded))))))
  (field 'domain (lambda (x) (and (hash? x) (positive? (hash-count x))
                                  (for/and ([(k vs) x])
                                    (and (ident? (symbol->string k))
                                         (set-of? vs (lambda (v) (or (exact-integer? v) (string? v) (boolean? v)))))))))
  #t)

;; ports: the effects.ports records; types: the spec's type table (symbol -> type).
(define (check-port-records ports [types (hasheq)])
  (unless (list? ports) (fail "port-field" "effects.ports must be a list"))
  (for ([h ports]) (check-port types h))
  (when (check-duplicates (map (lambda (h) (hash-ref h 'name)) ports))
    (fail "port-field" "duplicate port name"))
  #t)

;; Request slots of port `name`: (prefix tag-word-name) per slot, from the slot words
;; port__op__sK__... (kir-rules erasure; `__` is banned in names, so the split is exact).
(define (slot-tags s name)
  (for/list ([p (sig-slots s)]
             #:when (let ([parts (string-split (sig-port-name p) "__" #:trim? #f)])
                      (and (= (length parts) 4) (equal? (first parts) name)
                           (regexp-match? #px"^s[0-9]+$" (third parts)) (equal? (fourth parts) "tag"))))
    (define n (sig-port-name p))
    (list (substring n 0 (- (string-length n) 5)) n)))
(define (scoped? h) (let ([k (hash-ref h 'scope_key)]) (if (list? k) (member "project" k) (equal? k "project"))))

(define (check-ports! s)
  (check-port-records (sig-ports s) (sig-types s))
  (define inputs (sig-inputs s))
  (define (input n) (findf (lambda (p) (equal? (sig-port-name p) n)) inputs))
  (define words (map sig-port-name (sig-tail s)))
  (for ([h (sig-ports s)])
    (define tags (slot-tags s (hash-ref h 'name)))
    (when (and (pair? tags) (equal? (hash-ref h 'dry_run) "suppress"))
      (define d (input "dry"))
      (unless (and d (<= 0 (sig-port-min d)) (<= (sig-port-max d) 1))
        (fail "dry-run" "port ~a suppresses dry-run requests: the signature needs the input word dry (0..1)" (hash-ref h 'name))))
    (when (and (pair? tags) (scoped? h))
      (unless (input "project") (fail "scope" "port ~a is project-scoped: the signature needs the context input project" (hash-ref h 'name)))
      (for ([t tags])
        (unless (member (string-append (first t) "__val__project") words)
          (fail "scope" "port ~a is project-scoped: slot ~a has no one-word project field" (hash-ref h 'name) (first t))))))
  #t)

;; env: the symbolic environment (inputs by name); words: the row's O/E word values,
;; in sig-tail order.
(define (effect-obligations0 s env words path source oblige)
  (define w (for/hash ([p (sig-tail s)] [v words]) (values (sig-port-name p) v)))
  (for ([h (sig-ports s)])
    (for ([t (slot-tags s (hash-ref h 'name))])
      (define tag (hash-ref w (second t)))
      ;; EM-05: dry = 1 => none.
      (when (equal? (hash-ref h 'dry_run) "suppress")
        (oblige path (=> (= (hash-ref env "dry") 1) (= tag 0)) source "dry-run"))
      ;; EM-04: a request's project word is the context project.
      (when (scoped? h)
        (oblige path (=> (! (= tag 0)) (= (hash-ref w (string-append (first t) "__val__project")) (hash-ref env "project")))
                source "scope")))))

;; GET_LOCK name families (rev2 A2, Critic C2): server scope (it crosses tenant
;; databases), held to the outermost transaction end, counted re-entry, unsupported
;; on SQLite; external participants are recorded for G2E.
(define (check-locks locks)
  (unless (list? locks) (fail "lock" "locks must be a list"))
  (for ([l locks])
    (unless (and (keys-ok? l '(name template template_args timeout_s scope lifetime reentrant sqlite) '(participants))
                 (ident? (hash-ref l 'name)) (string? (hash-ref l 'template)) (positive? (string-length (hash-ref l 'template)))
                 (set-of? (hash-ref l 'template_args) ident?) (pos-int? (hash-ref l 'timeout_s))
                 (equal? (hash-ref l 'lifetime) "outermost_tx") (equal? (hash-ref l 'reentrant) "counted")
                 (equal? (hash-ref l 'sqlite) "unsupported"))
      (fail "lock" "lock ~s: bad record" l))
    (unless (equal? (hash-ref l 'scope) "server")
      (fail "lock" "lock ~a: scope must be server; GET_LOCK crosses tenant databases (C2)" (hash-ref l 'name)))
    (for ([p (hash-ref l 'participants '())])
      (unless (and (keys-ok? p '(role system site handed_to) '()) (equal? (hash-ref p 'role) "external")
                   (ident? (hash-ref p 'system)) (string? (hash-ref p 'site)) (equal? (hash-ref p 'handed_to) "g2e"))
        (fail "lock" "lock ~a: bad participant ~s" (hash-ref l 'name) p))))
  #t)

;; ---- S-IR (dsl-read) -> the same records. Symbols map - to _.
(define (u x) (string-replace (symbol->string x) "-" "_"))
(define (sfail fmt . xs) (fail "sir" (apply format fmt xs)))
;; dsl-read keeps text as a string (its printer writes (text cp ...)); accept both.
(define (text x) (match x [(? string?) x] [(list 'text (? exact-integer? cs) ...) (list->string (map integer->char cs))] [_ #f]))
(define (sval x)
  (cond [(eq? x 'true) #t] [(eq? x 'false) #f] [(exact-integer? x) x] [(equal? x '(ctor none)) 'null]
        [(text x) => values] [(symbol? x) (u x)] [else (sfail "unsupported value ~s" x)]))
(define (stype x)
  (match x
    [(? symbol?) (u x)]
    [(list 'option t) (hasheq 'option (stype t))]
    [(list 'record (list (? symbol? f) t) ...) (hasheq 'record (for/list ([f f] [t t]) (list (u f) (stype t) "always")))]
    [_ (sfail "unsupported type ~s" x)]))
(define (sfields head xs)
  (for/fold ([h (hasheq)]) ([x xs])
    (unless (and (pair? x) (symbol? (car x))) (sfail "~a: bad clause ~s" head x))
    (define k (string->symbol (u (car x))))
    (when (and (hash-has-key? h k) (not (eq? k 'op))) (sfail "~a: duplicate ~a" head k))
    (hash-set h k (if (eq? k 'op) (append (hash-ref h 'op '()) (list (cdr x))) (cdr x)))))
(define (sir-op o)
  (match o
    [(list (? symbol? n) cs ...)
     (define f (sfields "op" cs))
     (for/fold ([h (hasheq 'op (u n) 'in (stype (car (hash-ref f 'in))) 'out (stype (car (hash-ref f 'out))))])
               ([(k v) f] #:unless (memq k '(in out)))
       (case k
         [(max_per_step) (hash-set h k (car v))]
         [(codec) (hash-set h k (format "~s" v))]
         [else (sfail "op ~a: unknown clause ~a" n k)]))]
    [_ (sfail "bad op ~s" o)]))
(define (sir-failure v)
  (match v
    [(list 'swallow) (hasheq 'policy "swallow")]
    [(list (list 'propagate n)) (hasheq 'policy "propagate" 'status n)]
    [(list (list (and p (or 'default 'fail-open)) x)) (hasheq 'policy (u p) 'value (sval x))]
    [(list (list 'degrade-to q)) (hasheq 'policy "degrade_to" 'src (u q))]
    [_ (sfail "unsupported failure ~s" v)]))
(define (sir-port name cs)
  (for/fold ([h (hasheq 'name (u name))]) ([(k v) (sfields name cs)])
    (hash-set h (if (eq? k 'op) 'ops k)
      (case k
        [(kind sync dry_run delivery model legacy_phase) (u (car v))]
        [(phase) (map u v)]
        [(op) (map sir-op v)]
        [(failure) (sir-failure v)]
        [(requires_sweeper) (sval (car v))]
        [(idempotency) (match v [(or (list 'none) (list '(ctor none))) "none"]
                         [(list (list 'key e) (list 'window-s n)) (hasheq 'key (u e) 'window_s n)]
                         [_ (sfail "bad idempotency ~s" v)])]
        [(scope_key) (match v [(list (? symbol? k)) (u k)] [(list (list ks ...)) (map u ks)] [_ (sfail "bad scope-key ~s" v)])]
        [(memo staleness) (match v [(list 'per-request) "per_request"] [(list (list 'ttl-s n)) (hasheq 'ttl_s n)] [_ (sfail "bad ~a ~s" k v)])]
        [(verify) (match v [(list 'forall-valuations) "forall_valuations"] [(list (list 'bounded n)) (hasheq 'bounded n)] [_ (sfail "bad verify ~s" v)])]
        [(domain) (for/hasheq ([d v]) (values (string->symbol (u (car d))) (map sval (cdr d))))]
        [(crash_points) (for/list ([c v]) (match c [(list (? symbol? s)) (u s)] [_ (sfail "bad crash point ~s" c)]))]
        [else (sfail "port ~a: unknown field ~a" name k)]))))
(define (sir-lock name cs)
  (define f (sfields name cs))
  (for/fold ([h (hasheq 'name (u name))]) ([(k v) f])
    (case k
      [(template) (hash-set* h 'template (or (text (car v)) (sfail "bad template")) 'template_args (map u (cdr v)))]
      [(timeout_s) (hash-set h k (car v))]
      [(scope lifetime reentrant sqlite) (hash-set h k (u (car v)))]
      [(participants)
       (hash-set h k (for/list ([p v])
                       (match p
                         [(list 'external (? symbol? sys) site (list 'handed-to to))
                          (hasheq 'role "external" 'system (u sys) 'site (or (text site) (sfail "bad site")) 'handed_to (u to))]
                         [_ (sfail "bad participant ~s" p)])))]
      [else (sfail "lock-decl ~a: unknown field ~a" name k)])))
;; forms: dsl-read's S-IR forms -> (hasheq 'ports (...) 'locks (...)); other forms are ignored.
(define (sir->ports forms)
  (for/fold ([acc (hasheq 'ports '() 'locks '())] #:result (hasheq 'ports (reverse (hash-ref acc 'ports)) 'locks (reverse (hash-ref acc 'locks))))
            ([f forms])
    (match f
      [(list 'port (? symbol? n) cs ...) (hash-update acc 'ports (lambda (ps) (cons (sir-port n cs) ps)))]
      [(list 'lock-decl (? symbol? n) cs ...) (hash-update acc 'locks (lambda (ls) (cons (sir-lock n cs) ls)))]
      [_ acc])))

(module+ test
  (require rackunit)
  (define (rule-of thunk)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))]) (thunk) #f))
  (define types (hasheq 'qty (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 100)
                        'mode (hasheq 'enum '(("on" "1") ("off" "0")) 'storage "string")
                        'job (hasheq 'record '(("n" "qty" "always") ("m" (hasheq 'option "qty") "nullable")))))
  (define flags (hasheq 'name "flags" 'kind "control_read" 'sync "sync"
                        'ops (list (hasheq 'op "enabled" 'in "qty" 'out "bool"))
                        'phase '("pre_tx" "in_tx") 'failure (hasheq 'policy "default" 'value #f)
                        'memo "per_request" 'dry_run "execute" 'scope_key "tenant" 'model "flag_valuation"
                        'verify "forall_valuations" 'domain (hasheq 'flag_key '("a" "b"))))
  (define queue (hasheq 'name "events" 'kind "enqueue" 'sync "async"
                        'ops (list (hasheq 'op "created" 'in "job" 'out "unit" 'max_per_step 1))
                        'phase '("post_commit") 'legacy_phase "in_tx" 'failure (hasheq 'policy "swallow")
                        'requires_sweeper #t 'idempotency (hasheq 'key "issue_id" 'window_s 600)
                        'dry_run "suppress" 'scope_key '("tenant" "project") 'delivery "best_effort"
                        'crash_points '("enqueue_before_commit" "commit_after_enqueue")
                        'model "scripted_fanout" 'verify (hasheq 'bounded 4)))
  (define limiter (hasheq 'name "rate_limit" 'kind "consume_decide" 'sync "sync"
                          'ops (list (hasheq 'op "take" 'in "qty" 'out "mode" 'max_per_step 1))
                          'phase '("pre_tx") 'failure (hasheq 'policy "fail_open" 'value "on")
                          'idempotency "none" 'dry_run "execute" 'scope_key '("oauth_client" "tenant")
                          'delivery "at_most_once" 'model "token_bucket" 'verify "forall_valuations"))
  (define (ok? . ps) (check-port-records ps types))
  (define (rule . ps) (rule-of (lambda () (check-port-records ps types))))
  (check-true (ok? flags queue limiter))
  (check-true (ok? (hash-set flags 'failure (hasheq 'policy "retry" 'max 3 'then (hasheq 'policy "propagate" 'status 503)))))
  (check-true (ok? (hash-set limiter 'failure (hasheq 'policy "default" 'value "off"))))
  (check-true (ok? (hash-set* flags 'ops (list (hasheq 'op "j" 'in "qty" 'out "job")) 'failure (hasheq 'policy "default" 'value (hasheq 'n 3 'm 'null)))))
  ;; EM-02: a fail_open/default value of the wrong type.
  (check-equal? (rule (hash-set flags 'failure (hasheq 'policy "default" 'value 1))) "port-failure" "EM-02: default 1 for bool must be rejected")
  (check-equal? (rule (hash-set limiter 'failure (hasheq 'policy "fail_open" 'value "maybe"))) "port-failure" "EM-02: fail_open off-enum must be rejected")
  (check-equal? (rule (hash-set* flags 'ops (list (hasheq 'op "q" 'in "qty" 'out "qty")) 'failure (hasheq 'policy "default" 'value 101)))
                "port-failure" "EM-02: an out-of-range int value must be rejected")
  (check-equal? (rule (hash-set* flags 'ops (list (hasheq 'op "q" 'in "qty" 'out "nosuch")) 'failure (hasheq 'policy "default" 'value 1)))
                "port-failure" "EM-02: an unknown out type fails closed")
  ;; EM-03: an enqueue op read as an input word with a result.
  (check-equal? (rule (hash-set queue 'ops (list (hasheq 'op "check" 'in "qty" 'out "bool")))) "port-kind"
                "EM-03: an enqueue result feeding guards must be rejected")
  (check-true (ok? (hash-set queue 'ops (list (hasheq 'op "created" 'in "job" 'out "unit")))))
  ;; EM-06: sync missing.
  (check-equal? (rule (hash-remove flags 'sync)) "port-field" "EM-06: a missing sync must be rejected")
  (for ([k '(name kind ops phase failure dry_run scope_key model verify)])
    (check-equal? (rule (hash-remove flags k)) "port-field" (format "missing ~a" k)))
  ;; EM-08: delivery missing on a request kind; optional on a control read.
  (check-equal? (rule (hash-remove queue 'delivery)) "port-delivery" "EM-08: an enqueue without delivery must be rejected")
  (check-equal? (rule (hash-remove limiter 'delivery)) "port-delivery" "EM-08: a consume_decide without delivery must be rejected")
  (check-true (ok? (hash-set flags 'delivery "at_least_once")))
  (check-equal? (rule (hash-set queue 'delivery "exactly_once")) "port-field")
  ;; EM-09: consume_decide as an input word.
  (check-equal? (rule (hash-set limiter 'ops (list (hasheq 'op "take" 'in "qty" 'out "mode")))) "port-kind"
                "EM-09: consume_decide as an input word must be rejected")
  ;; EM-10: execute with post_commit only.
  (check-equal? (rule (hash-set* queue 'dry_run "execute" 'failure (hasheq 'policy "propagate" 'status 500))) "port-dry-run"
                "EM-10: execute with a post_commit-only phase must be rejected")
  (check-true (ok? (hash-set* queue 'dry_run "execute" 'phase '("in_tx" "post_commit") 'legacy_phase "pre_tx")))
  (check-equal? (rule (hash-set queue 'dry_run "simulate")) "port-dry-run")
  ;; legacy_phase, requires_sweeper, domain (G2S-DAG G2-29 row).
  (check-equal? (rule (hash-set queue 'legacy_phase "post_commit")) "port-field")
  (check-equal? (rule (hash-set queue 'legacy_phase "in-tx")) "port-field")
  (check-equal? (rule (hash-remove queue 'requires_sweeper)) "port-sweeper")
  (check-equal? (rule (hash-set queue 'requires_sweeper #f)) "port-sweeper")
  (check-equal? (rule (hash-set queue 'requires_sweeper "yes")) "port-field")
  (check-equal? (rule (hash-set flags 'domain (hasheq))) "port-field")
  (check-equal? (rule (hash-set flags 'domain (hasheq 'k '("a" "a")))) "port-field")
  ;; Other vocabularies and shapes.
  (check-equal? (rule (hash-set flags 'kind "control-read")) "port-field")
  (check-equal? (rule (hash-set flags 'phase '())) "port-field")
  (check-equal? (rule (hash-set flags 'phase '("pre_tx" "pre_tx"))) "port-field")
  (check-equal? (rule (hash-set flags 'phase '("post_commit"))) "port-kind")
  (check-equal? (rule (hash-set flags 'scope_key "world")) "port-field")
  (check-equal? (rule (hash-set flags 'memo (hasheq 'ttl_s 0))) "port-field")
  (check-equal? (rule (hash-set flags 'model "fake")) "port-field")
  (check-equal? (rule (hash-set flags 'verify (hasheq 'bounded 0))) "port-field")
  (check-equal? (rule (hash-set queue 'idempotency (hasheq 'key "issue_id"))) "port-field")
  (check-equal? (rule (hash-set queue 'crash_points '())) "port-field")
  (check-equal? (rule (hash-set flags 'failure (hasheq 'policy "propagate" 'status 42))) "port-field")
  (check-equal? (rule (hash-set flags 'failure (hasheq 'policy "retry" 'max 1 'then (hasheq 'policy "retry" 'max 1 'then (hasheq 'policy "swallow"))))) "port-field")
  (check-equal? (rule (hash-set flags 'ops '())) "port-field")
  (check-equal? (rule (hash-set flags 'ops (list (hasheq 'op "a" 'in "qty" 'out "bool") (hasheq 'op "a" 'in "qty" 'out "bool")))) "port-field")
  (check-equal? (rule (hash-set flags 'ops (list (hasheq 'op "a" 'in "qty")))) "port-field")
  (check-equal? (rule (hash-set queue 'ops (list (hasheq 'op "a" 'in "qty" 'out "unit" 'max_per_step 0)))) "port-field")
  (check-equal? (rule flags flags) "port-field")
  ;; Locks: server scope only.
  (define lock (hasheq 'name "issue_seq" 'template "fg:issue-seq:%d" 'template_args '("project_id") 'timeout_s 30
                       'scope "server" 'lifetime "outermost_tx" 'reentrant "counted" 'sqlite "unsupported"
                       'participants (list (hasheq 'role "external" 'system "legacy_app" 'site "Issue::modify()" 'handed_to "g2e"))))
  (check-true (check-locks (list lock)))
  (check-equal? (rule-of (lambda () (check-locks (list (hash-set lock 'scope "tenant"))))) "lock")
  (check-equal? (rule-of (lambda () (check-locks (list (hash-set lock 'lifetime "savepoint"))))) "lock")
  ;; S-IR: the same records.
  (define sir '((port events (kind enqueue) (sync async) (op created (in job) (out unit) (max-per-step 1))
                      (phase post-commit) (legacy-phase in-tx) (failure swallow) (requires-sweeper true)
                      (idempotency (key issue-id) (window-s 600)) (dry-run suppress) (scope-key (tenant project))
                      (delivery best-effort) (crash-points (enqueue-before-commit) (commit-after-enqueue))
                      (model scripted-fanout) (verify (bounded 4)))
                (lock-decl issue-seq (template (text 120) project-id) (timeout-s 30) (scope server)
                           (lifetime outermost-tx) (reentrant counted) (sqlite unsupported)
                           (participants (external legacy-app (text 77) (handed-to g2e))))
                (spec-module m (language g2s 1))))
  (define conv (sir->ports sir))
  (check-equal? (hash-ref conv 'ports) (list queue))
  (check-equal? (hash-ref conv 'locks)
                (list (hash-set* lock 'name "issue_seq" 'template "x" 'participants
                                 (list (hasheq 'role "external" 'system "legacy_app" 'site "M" 'handed_to "g2e")))))
  (check-equal? (rule-of (lambda () (sir->ports '((port p (kind enqueue) (kind append)))))) "sir"))

;; ---- the emit-token <-> request-slot link on K-IR rows (G2S-07; RATIFY "Orchestrator rulings after
;; W5", the G2-34 advisory on protocol-rules.rkt:80). kir-verify calls effect-obligations once per row
;; with the row as `source`, so the link reads the row's effects column here (kir-verify unchanged):
;;  - per port op with request slots, the number of slots whose tag is some never exceeds the row's
;;    (emit P O _) tokens: no request escapes the protocol judgment of its phase (rule "slot-link",
;;    an obligation: tags are symbolic). A token with its slot none is allowed (a conditional or a
;;    dry-run-suppressed request; EM-05 obliges the suppression itself);
;;  - an (emit P O _) token on a declared request-kind port whose op has no request slot names a
;;    request no K-IR word carries (rule "slot-link", static).
(define (effect-obligations s env words path source oblige)
  (effect-obligations0 s env words path source oblige)
  (slot-link s words path source oblige))
(define (slot-op t) (second (string-split (first t) "__" #:trim? #f)))
(define (slot-link s words path row oblige)
  (define w (for/hash ([p (sig-tail s)] [v words]) (values (sig-port-name p) v)))
  (define effects (sig-row-effects s row))
  (define (tokens p o)
    (for/sum ([e effects]) (match e [(list "emit" (== p) (== o) _) 1] [_ 0])))
  (for ([h (sig-ports s)])
    (define p (hash-ref h 'name))
    (define tags (slot-tags s p))
    (for ([o (remove-duplicates (map slot-op tags))])
      (define requests (apply + (for/list ([t tags] #:when (equal? (slot-op t) o)) (if (= (hash-ref w (second t)) 0) 0 1))))
      (oblige path (<= requests (tokens p o)) row "slot-link"))
    (when (member (hash-ref h 'kind) request-kinds)
      (for ([e effects])
        (match e
          [(list "emit" (== p) o _)
           (unless (member o (map slot-op tags))
             (fail "slot-link" "emit ~a ~a: the op has no request slot (max_per_step), so no K-IR word carries the request" p o))]
          [_ (void)])))))

