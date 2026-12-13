#lang racket/base
;; G2S kernel rule-soundness and well-formedness (G2S-03; G2S-DESIGN §2.4 item 4, Critic C15).
;; tcb-report class: support.
;;
;; Independent of Shen: the kernel's datatype blocks are parsed from the .shen bytes (the
;; reader of compiler/lang/g2s-decl.rkt), and every rule P1..Pn |- C is checked here against
;; executable membership predicates written in Racket (in-T?), never against the Shen rules.
;;
;; WF   every rule: side conditions only (element? ...), (k.lit-in? X lit lit), (k.coll-known? C);
;;      a `: verified` premise only in the one canonical guard shape X : i64; (k.in? X lit lit)
;;      with integer-literal bounds (so G-1, (k.in? X (i64 "..") ..), is rejected); left rules
;;      (X : A >> P from X : B >> P) form a DAG over type heads.
;; OBL  every rule gets the obligation in-P1? & ... & in-Pn? => in-C?, decided by enumerating its
;;      metavariables over pools of S-IR terms to depth 3. The integer pool holds every T-RANGE
;;      bound of the construct table and bound +-1, 0, +-(2^61-1) and +-2^61 (KS-2). Type-level
;;      metavariables range over well-formed types, except those a side condition mentions,
;;      which also range over ill-formed values (the side condition is what filters them).
;;      Left rules get the reverse obligation (in-C-hypothesis? => in-P-hypotheses?). Double-line
;;      (====) rules get both: the introduction obligation and, for each premise Pi, the
;;      elimination obligation in-C? => in-Pi?.
;;      Rules under test: the kernel files, the generated T-RANGE/T-NEW instances of every admitted
;;      width x signedness, and the G2S-01 n-ary call schemata (arity 1..call-max-arity) against a
;;      reference signature table. The other per-module generated instances (tables, queries, qfn,
;;      fsig facts, ports, errors, locks) are WF-checked only (g2s-kx.rkt suite sound).
;; KS-1 for every rule with premises, each one-premise-dropped mutant must FAIL its obligation
;;      (a premise no enumeration needs is reported as vacuous: the rule is over-constrained or
;;      the pools are too small, and either is a finding).
;;
;; Semantics (the reference the rules are checked against, DSL-KERNEL K7-K9, G2S-DESIGN §1.6):
;; expressions evaluate nondeterministically to the set of outcomes of every branch (so an
;; ill-typed dead branch is still caught); outcomes are values, NULL, a declared range error, or
;; `bad` (stuck: a type error). Statements run on an abstract phase machine
;; out / post / (in D) / (err D) / done with the effect discipline of EM-01/07/10 and EM-LP1.
;; post (G2S-03b b-eff) is out right after an outermost commit, protocol-rules' `committed`
;; (G2-29): an outermost tx ends there, a post-commit emit needs it, and an end phase post also
;; satisfies out (ph<=).
;; G2S-03c adds the meanings of the DML writes (update/soft-delete/delete), read-page, order keys,
;; keyset, page fields, map, link-header and respond headers (DECIDE ruling 2026-12-10).
;;
;;   racket compiler/lang/kernel-sound.rkt [--report FILE] KERNEL.shen ... [-- GEN.shen ...]
(require racket/list racket/string racket/match racket/file racket/port racket/runtime-path "g2s-table.rkt" "g2s-decl.rkt" "g2s-gen.rkt")
(provide parse-datatypes wf-check obligation-holds? check-files boundary-ints
         (struct-out rule) range-bounds-ref)

;; ---------------------------------------------------------------- parsing
(struct rule (dt index premises concl kind text) #:transparent)
;; premises: list of (list 'j term type) | (list 'if cond) | (list 'hyp (list (term type) ...) term type)
;; kind: 'right | 'left (conclusion has >>)

(define (unbracket x)
  (cond [(bracket? x) (map unbracket (bracket-items x))]
        [(pair? x) (map unbracket x)]
        [else x]))
;; [a | b] -> (a . b)
(define BAR (string->symbol "|"))
(define (bar x)
  (cond [(and (bracket? x) (memq BAR (bracket-items x)))
         (define items (bracket-items x))
         (define-values (hd tl) (splitf-at items (lambda (e) (not (eq? e BAR)))))
         (append (map bar hd) (bar (cadr tl)))]
        [(bracket? x) (map bar (bracket-items x))]
        [(pair? x) (cons 'type (map bar x))]   ; (..) in a term position is a type application
        [else x]))
(define (type-of x) (cond [(pair? x) (map type-of x)] [(bracket? x) (map type-of (bracket-items x))] [else x]))

(define COMMA (string->symbol ",")) (define SEMI (string->symbol ";"))
(define (rule-line? x) (and (symbol? x) (regexp-match? #rx"^(_+|=+)$" (symbol->string x))))

(define (split-on toks sep)
  (let loop ([ts toks] [cur '()] [acc '()])
    (cond [(null? ts) (reverse (if (null? cur) acc (cons (reverse cur) acc)))]
          [(eq? (car ts) sep) (loop (cdr ts) '() (cons (reverse cur) acc))]
          [else (loop (cdr ts) (cons (car ts) cur) acc)])))

;; "t : T" or "t : T, u : U >> v : V"
(define (parse-judgment toks)
  (define (tt ts)
    (define-values (a b) (splitf-at ts (lambda (e) (not (eq? e ':)))))
    (unless (and (= (length a) 1) (= (length b) 2)) (error 'kernel-sound "malformed judgment ~s" ts))
    (list (bar (car a)) (type-of (cadr b))))
  (cond
    [(and (pair? toks) (eq? (car toks) 'if)) (list 'if (unbracket (cadr toks)))]
    [(memq '>> toks)
     (define-values (h c) (splitf-at toks (lambda (e) (not (eq? e '>>)))))
     (define hyps (map tt (split-on h COMMA)))
     (list* 'hyp hyps (if (= (length (cdr c)) 1) (list (cadr c) 'sequent) (tt (cdr c))))]
    [else (cons 'j (tt toks))]))

(define (tokens-of-datatype body)
  ;; the reader turns "X : T;" into symbols X, :, T; and "T;" into the symbol T; -- split the ';'
  (append*
   (for/list ([x body])
     (cond [(and (symbol? x) (regexp-match #rx"^(.+);$" (symbol->string x)))
            => (lambda (m) (list (string->symbol (cadr m)) SEMI))]
           [(and (symbol? x) (regexp-match #rx"^(.+),$" (symbol->string x)))
            => (lambda (m) (list (string->symbol (cadr m)) COMMA))]
           [(eq? x SEMI) (list SEMI)]
           [else (list x)]))))

(define (parse-datatypes bs)
  (define forms (read-shen-forms (regexp-replace* #rx#";" (regexp-replace* #rx#"," bs #" , ") #" ; ")))
  (append*
   (for/list ([f forms] #:when (and (pair? f) (eq? (car f) 'datatype)))
     (define name (cadr f))
     (define toks (tokens-of-datatype (cddr f)))
     ;; a rule = premises up to a rule line, then the conclusion up to its ';'
     (let loop ([ts toks] [i 0] [acc '()])
       (define-values (prem rest) (splitf-at ts (lambda (e) (not (rule-line? e)))))
       (cond
         [(null? rest) (reverse acc)]
         [else
          (define after (cdr rest))
          (define-values (concl more) (splitf-at after (lambda (e) (not (eq? e SEMI)))))
          (define ps (filter pair? (map (lambda (p) (and (pair? p) p))
                                        (split-prem prem))))
          (define c (parse-judgment concl))
          (define double? (regexp-match? #rx"^=" (symbol->string (car rest))))
          (define r (rule name i (map parse-judgment ps) c (if (eq? (car c) 'hyp) 'left 'right)
                          (format "~a#~a[~a]" name i (string-join (map (lambda (x) (format "~a" x)) concl) " "))))
          (loop (if (pair? more) (cdr more) '()) (add1 i)
                (if double? (cons (struct-copy rule r [kind 'double]) acc) (cons r acc)))])))))

;; premises are ';'-separated; an `if (...)` item stands alone
(define (split-prem toks)
  (let loop ([ts toks] [cur '()] [acc '()])
    (cond [(null? ts) (reverse (if (null? cur) acc (cons (reverse cur) acc)))]
          [(eq? (car ts) SEMI) (loop (cdr ts) '() (if (null? cur) acc (cons (reverse cur) acc)))]
          [(and (eq? (car ts) 'if) (null? cur)) (loop (cddr ts) '() (cons (list 'if (cadr ts)) acc))]
          [else (loop (cdr ts) (cons (car ts) cur) acc)])))

;; ---------------------------------------------------------------- WF
(define allowed-side '(element? k.lit-in? k.coll-known?))
(define (wf-check rules)
  (define errs '())
  (define (bad! r fmt . xs) (set! errs (cons (format "~a: ~a" (rule-text r) (apply format fmt xs)) errs)))
  (for ([r rules])
    (for ([p (rule-premises r)])
      (match p
        [(list 'if c)
         (unless (and (pair? c) (memq (car c) allowed-side)) (bad! r "side condition ~s not allowed" c))
         (when (and (pair? c) (eq? (car c) 'k.lit-in?) (not (and (= (length c) 4) (exact-integer? (caddr c)) (exact-integer? (cadddr c)))))
           (bad! r "k.lit-in? bounds must be integer literals"))]
        [(list 'j t 'verified) (check-guard r t bad!)]
        [(list* 'hyp hyps _)
         (for ([h hyps]) (when (eq? (cadr h) 'verified) (check-guard r (car h) bad!)))]
        [_ (void)])))
  ;; left-rule DAG: X : A >> P  <-  X : B, ... >> P   gives A -> B
  (define edges
    (for/list ([r rules] #:when (eq? (rule-kind r) 'left)
               [p (rule-premises r)] #:when (eq? (car p) 'hyp)
               [h (cadr p)] #:when (not (eq? (cadr h) 'verified)))
      (cons (head-of (cadr (car (cadr (rule-concl r))))) (head-of (cadr h)))))
  (define (reach? a b seen)
    (for/or ([e edges] #:when (equal? (car e) a))
      (or (equal? (cdr e) b) (and (not (member (cdr e) seen)) (reach? (cdr e) b (cons (cdr e) seen))))))
  (for ([e edges]) (when (reach? (cdr e) (car e) '()) (set! errs (cons (format "left-rule cycle through ~a" (car e)) errs))))
  (reverse errs))
(define (head-of t) (if (pair? t) (car t) t))
(define (check-guard r t bad!)
  (match t
    [(list 'type 'k.in? (? symbol?) (? exact-integer?) (? exact-integer?)) (void)]
    [_ (bad! r "a verified premise must be (k.in? X lit lit), got ~s" t)]))

;; ---------------------------------------------------------------- reference semantics
(define (range-bounds-ref w s)       ; independent of g2s-gen.rkt's int-bounds
  (if (eq? s 'signed) (values (- (expt 2 (sub1 w))) (sub1 (expt 2 (sub1 w)))) (values 0 (sub1 (expt 2 w)))))
(define lint (sub1 (expt 2 61)))
(define i64-lo (- (expt 2 63))) (define i64-hi (sub1 (expt 2 63)))
(define colls '(utf8mb3_general_ci utf8mb3_bin utf8mb4_bin latin1_swedish_ci utf8mb4_unicode_ci))

;; reference declarations used by enumeration (a small module: two range types, one table ...)
(define range-types (make-hash))      ; name -> (lo . hi)
(define int-types '(i64 lock01))
(define (int-ty? t) (or (memq t int-types) (hash-has-key? range-types t)))
(define (eqable? t) (or (int-ty? t) (memq t '(boolean date datetime instant))
                        (and (pair? t) (memq (car t) '(text rows)) (wf-type? t))))
(define (ordable? t) (or (int-ty? t) (memq t '(date datetime))
                         (and (pair? t) (eq? (car t) 'text) (wf-type? t))))
(define (wf-type? t)
  (match t
    [(or 'i64 'boolean 'date 'datetime 'instant 'unit 'lock01 'rnil) #t]
    ;; G2S-03c: opaque page cursors, the reference cursor type cur1 (a declared (cursor ...) type),
    ;; link header values, and the response-only array of a page map
    [(or 'page-cursor 'cur1 'link-value) #t]
    [(list 'array a) (wf-type? a)]
    [(? symbol?) (hash-has-key? range-types t)]
    [(list 'text c) (and (memq c colls) #t)]
    [(list 'option a) (wf-type? a)]
    [(list 'patch a) (wf-type? a)]
    [(list 'rows tb) (and (assq tb tables) #t)]
    [(list 'rcons f a r) (and (symbol? f) (wf-type? a) (wf-type? r))]
    [_ #f]))
(define tables '((issue tenant) (cfgt cfg)))
(define locks '(lk))
(define http-errs '(lock-busy))
(define ports '((pin port-input (port-phase out) (port-phase in)) (ppost port-input port-post-commit)
                (pdry port-post-commit port-dry-suppress) (plegacy port-legacy-in-tx) (psupp port-dry-suppress)
                ;; an enqueue/append/consume-decide port in readable phases: no port-input (K6, EM-03/09)
                (peff (port-phase out) (port-phase in))))
;; reference function signatures for the n-ary call schemata (G2S-01, arity 1..call-max-arity)
(define fsigs '((f1 (i64) i64) (f2 (i64 (text utf8mb4_bin)) boolean) (f3 (i64 boolean r8s) (option i64))
                (f4 (i64 i64 i64 i64) r8s)))
(define (port-has? p f) (let ([e (assq p ports)]) (and e (member f (cdr e)) #t)))

;; Shen-level values (value kernel): X : i64 means a Shen integer within the lint bound or a
;; canonical limb pair [k.i64 H L]
(define (shen-i64? x)
  (or (and (exact-integer? x) (<= (- lint) x lint))
      (match x [(list 'k.i64 (? exact-integer? h) (? exact-integer? l))
                (and (<= (- (expt 2 31)) h (sub1 (expt 2 31))) (<= 0 l (sub1 (expt 2 32)))
                     (> (abs (+ (* h (expt 2 32)) l)) lint))]
             [_ #f])))
(define (limb->int x) (if (exact-integer? x) x (+ (* (cadr x) (expt 2 32)) (caddr x))))

(define (in-shen-val? x t)
  (match t
    ['i64 (shen-i64? x)]
    ['string (string? x)]
    ['number (exact-integer? x)]
    ['boolean (boolean-sym? x)]
    ['lock01 (and (shen-i64? x) (memv (limb->int x) '(0 1)) #t)]
    [(? symbol?) (let ([b (hash-ref range-types t #f)]) (and b (shen-i64? x) (<= (car b) (limb->int x) (cdr b))))]
    [(list 'option a) (match x [(list 'none) #t] [(list 'some v) (in-shen-val? v a)] [_ #f])]
    [(list 'patch a) (match x [(list 'absent) #t] [(list 'null) #t] [(list 'value v) (in-shen-val? v a)] [_ #f])]
    [(list 'text c) (match x [(list 'txt c2 (? string?)) (and (eq? c c2) (memq c colls) #t)] [_ #f])]
    [_ #f]))
(define (boolean-sym? x) (memq x '(true false)))

;; expression outcomes: (v ty-class) values are tagged
;;   (int n) (bool b) (txt s) (opt #f|v) (date n) (instant n) unit (rec ((f . v) ...)) | 'null | 'rerr | 'bad
(define (outcomes t)
  (define (o1 x) (list x))
  (define (strict2 a b f) (for*/list ([x (outcomes a)] [y (outcomes b)]) (cond [(or (eq? x 'bad) (eq? y 'bad)) 'bad]
                                                                            [(or (eq? x 'rerr) (eq? y 'rerr)) 'rerr]
                                                                            [else (f x y)])))
  (define (int2 a b f #:null [nul 'null])
    (strict2 a b (lambda (x y) (cond [(or (eq? x 'null) (eq? y 'null)) nul]
                                     [(and (int? x) (int? y)) (f (cadr x) (cadr y))] [else 'bad]))))
  (define (fit n) (if (<= i64-lo n i64-hi) `(int ,n) 'rerr))
  (match t
    [(list 'lit v) (o1 (shen->val v))]
    [(list 'lit-text (? string? s)) (o1 `(txt ,s))]
    [(list 'i64 (? string? s)) (o1 (let ([n (and (regexp-match? #rx"^(0|-?[1-9][0-9]*)$" s) (string->number s))]) (if n (fit n) 'rerr)))]
    [(list 'none) (o1 '(opt #f))]
    [(list 'some e) (for/list ([x (outcomes e)]) (if (val? x) `(opt ,x) (if (eq? x 'null) 'bad x)))]
    [(list 'unit) (o1 'unit)]
    [(list 'rows tb sp) (o1 (if (and (assq tb tables) (memq sp '(pre post))) `(rowsv ,tb) 'bad))]
    [(list 'add a b) (int2 a b (lambda (x y) (fit (+ x y))))]
    [(list 'sub a b) (int2 a b (lambda (x y) (fit (- x y))))]
    [(list 'min2 a b) (int2 a b (lambda (x y) `(int ,(min x y))) #:null 'bad)]
    [(list 'max2 a b) (int2 a b (lambda (x y) `(int ,(max x y))) #:null 'bad)]
    [(list 'div a b) (int2 a b (lambda (x y) (if (zero? y) 'null `(int ,(quotient x y)))))]
    [(list (and op (or 'eq 'ne 'le 'lt 'ge 'gt)) a b)
     (strict2 a b (lambda (x y) (cmp-out op x y)))]
    [(list 'some-is o v) (strict2 o v (lambda (x y) (match x [(list 'opt #f) '(bool false)]
                                                       [(list 'opt w) (if (same-class? w y) '(bool true) 'bad)] [_ 'bad])))]
    [(list 'if c a b) (append (for/list ([x (outcomes c)] #:unless (bool? x)) (if (eq? x 'rerr) 'rerr 'bad))
                              (outcomes a) (outcomes b))]
    [(list 'collate e c) (if (memq c colls) (for/list ([x (outcomes e)]) (if (or (txt? x) (not (val? x))) x 'bad)) (o1 'bad))]
    [(list 'coalesce a b) (append (for/list ([x (outcomes a)] #:unless (eq? x 'null)) x) (outcomes b))]
    [(list 'get-or a b) (append (filter (lambda (x) (not (eq? x 'skip))) (for/list ([x (outcomes a)]) (match x [(list 'opt #f) 'skip] [(list 'opt w) w] [_ (if (eq? x 'rerr) x 'bad)]))) (outcomes b))]
    [(list 'trim e) (for/list ([x (outcomes e)]) (if (and (val? x) (not (txt? x))) 'bad x))]
    [(list 'blank? e) (for/list ([x (outcomes e)]) (cond [(txt? x) '(bool true)] [(val? x) 'bad] [(eq? x 'null) 'bad] [else x]))]
    [(list 'to-text e) (for/list ([x (outcomes e)]) (cond [(int? x) '(txt "")] [(val? x) 'bad] [(eq? x 'null) 'bad] [else x]))]
    [(list 'pad-left-nontrunc e n p)
     (for*/list ([x (outcomes e)] [y (outcomes n)] [z (outcomes p)])
       (cond [(memq 'bad (list x y z)) 'bad] [(memq 'rerr (list x y z)) 'rerr] [(and (txt? x) (int? y) (txt? z)) '(txt "")] [else 'bad]))]
    [(list* 'concat es) (if (null? es) (o1 'bad) (let ([os (append-map outcomes es)]) (if (andmap (lambda (x) (or (txt? x) (eq? x 'rerr))) os) (o1 '(txt "")) (o1 'bad))))]
    [(list 'record) (o1 '(rec ()))]
    [(list* 'record (list f e) fs) (for*/list ([x (outcomes e)] [r (outcomes (cons 'record fs))])
                                     (cond [(or (eq? x 'bad) (eq? r 'bad) (not (symbol? f))) 'bad] [(or (eq? x 'rerr) (eq? r 'rerr)) 'rerr]
                                           [(and (val? x) (pair? r) (eq? (car r) 'rec)) `(rec ((,f . ,x) . ,(cadr r)))] [else 'bad]))]
    ;; G2S-03c. A field of a bound result name: a page's next/prev (an opaque cursor or none) and
    ;; has_more, a DML result's affected (changed rows) and last-id. Any other field is stuck.
    [(list 'dot (? symbol?) f)
     (case f [(next prev) '((opt #f) (opt (cur)))] [(has_more) '((bool true) (bool false))]
       [(affected last-id) `((int 0) (int ,i64-hi))] [else (o1 'bad)])]
    ;; (map rs (row r e)): rs must be a page's rows; each element is an outcome of e, never NULL
    [(list 'map rs (list 'row (? symbol?) e))
     (if (page-rows-term? rs)
         (cons '(arr) (for/list ([x (outcomes e)]) (cond [(memq x '(bad null)) 'bad] [(eq? x 'rerr) 'rerr] [else `(arr ,x)])))
         (o1 'bad))]
    [(list 'link-header n p)
     (for*/list ([x (outcomes n)] [y (outcomes p)])
       (cond [(or (not (cursor-opt? x)) (not (cursor-opt? y))) (if (or (eq? x 'rerr) (eq? y 'rerr)) 'rerr 'bad)] [else '(lnk)]))]
    [(list 'today-of e) (for/list ([x (outcomes e)]) (cond [(eq? x 'rerr) 'rerr] [(and (pair? x) (eq? (car x) 'instant)) '(date 0)] [else 'bad]))]
    [(list* (and op (or 'and 'or)) es)
     (if (null? es) (o1 'bad) (let ([os (append-map outcomes es)]) (if (andmap (lambda (x) (or (bool? x) (eq? x 'rerr))) os) (o1 '(bool true)) (o1 'bad))))]
    [(list 'not e) (for/list ([x (outcomes e)]) (if (or (bool? x) (eq? x 'rerr)) x 'bad))]
    ;; a call of a reference function: stuck unless the arity matches and every argument outcome is
    ;; a value of its declared type (or a range error); a result is any value of the declared result
    ;; type, represented by its boundary values
    [(list* 'call f xs)
     (match (assq f fsigs)
       [(list _ as b)
        #:when (= (length as) (length xs))
        (define os (for/list ([x xs] [a as]) (for/list ([o (outcomes x)]) (cond [(eq? o 'rerr) 'rerr] [(and (val? o) (val-in? o a)) 'ok] [else 'bad]))))
        (remove-duplicates
         (append (if (ormap (lambda (l) (memq 'bad l)) os) '(bad) '())
                 (if (ormap (lambda (l) (memq 'rerr l)) os) '(rerr) '())
                 (if (andmap (lambda (l) (memq 'ok l)) os) (reps b) '())))]
       [_ (o1 'bad)])]
    [_ (o1 'bad)]))
;; boundary values of a type (the result of a reference call)
(define (reps t)
  (match t
    [(? int-ty?) (let ([b (hash-ref range-types t #f)])
                   (cond [b (list `(int ,(car b)) `(int ,(cdr b)))] [(eq? t 'lock01) '((int 0) (int 1))]
                         [else `((int ,i64-lo) (int ,i64-hi))]))]
    ['boolean '((bool true) (bool false))]
    ['unit '(unit)]
    [(list 'text c) '((txt ""))]
    [(list 'option a) (cons '(opt #f) (for/list ([v (reps a)]) `(opt ,v)))]
    ['rnil '((rec ()))]
    [(list 'rcons f a r) (for*/list ([v (reps a)] [m (reps r)]) `(rec ((,f . ,v) . ,(cadr m))))]
    ['date '((date 0))] ['instant '((instant 0))] [(list 'rows tb) `((rowsv ,tb))]
    [_ '(bad)]))
(define (shen->val v)
  (match v
    [(? exact-integer?) `(int ,v)]
    [(list 'k.i64 _ _) (if (shen-i64? v) `(int ,(limb->int v)) 'bad)]
    [(? boolean-sym?) `(bool ,v)]
    [(? string?) `(txt ,v)]
    [(list 'txt _ (? string? x)) `(txt ,x)]
    [(list 'none) '(opt #f)]
    [(list 'some w) (let ([x (shen->val w)]) (if (val? x) `(opt ,x) 'bad))]
    [_ 'bad]))
(define (val? x) (or (eq? x 'unit) (and (pair? x) (memq (car x) '(int bool txt opt date instant rec rowsv cur arr lnk)) #t)))
(define (page-rows-term? t) (match t [(list 'dot (? symbol?) 'rows) #t] [_ #f]))
(define (cursor-opt? x) (or (equal? x '(opt #f)) (equal? x '(opt (cur)))))
(define (int? x) (and (pair? x) (eq? (car x) 'int)))
(define (bool? x) (and (pair? x) (eq? (car x) 'bool)))
(define (txt? x) (and (pair? x) (eq? (car x) 'txt)))
(define (same-class? x y) (and (val? x) (val? y) (pair? x) (pair? y) (eq? (car x) (car y))))
(define (cmp-out op x y)
  (cond [(or (eq? x 'null) (eq? y 'null)) 'bad]
        [(not (cmp-ok? (if (memq op '(eq ne)) 'eq 'ord) x y)) 'bad]
        [else '(bool true)]))
(define (cmp-ok? kind x y)
  (and (same-class? x y)
       (case kind
         [(eq) (and (memq (car x) '(int bool txt date instant rowsv)) (equal? (and (eq? (car x) 'rowsv) x) (and (eq? (car y) 'rowsv) y)))]
         [(ord) (memq (car x) '(int txt date))])
       #t))

;; value outcome in type
(define (val-in? x t)
  (match t
    [(? int-ty?) (and (int? x) (let ([n (cadr x)] [b (hash-ref range-types t #f)])
                                 (cond [b (<= (car b) n (cdr b))] [(eq? t 'lock01) (and (memv n '(0 1)) #t)] [else (<= i64-lo n i64-hi)])))]
    ['boolean (bool? x)]
    ['unit (eq? x 'unit)]
    [(list 'text c) (and (memq c colls) (txt? x) #t)]
    [(list 'option a) (and (pair? x) (eq? (car x) 'opt) (or (not (cadr x)) (val-in? (cadr x) a)))]
    ['rnil (equal? x '(rec ()))]
    [(list 'rcons f a r) (match x [(list 'rec (cons (cons (== f) v) more)) (and (val-in? v a) (val-in? `(rec ,more) r))] [_ #f])]
    ['date (and (pair? x) (eq? (car x) 'date))]
    [(list 'rows tb) (equal? x `(rowsv ,tb))]
    ['instant (and (pair? x) (eq? (car x) 'instant))]
    [(or 'page-cursor 'cur1) (equal? x '(cur))]
    ['link-value (equal? x '(lnk))]
    [(list 'array a) (and (pair? x) (eq? (car x) 'arr) (andmap (lambda (v) (val-in? v a)) (cdr x)))]
    [_ #f]))
;; in-(expr T N)?: every outcome is a value of T, a declared range error, or NULL when N = nl
(define (in-expr? e t n)
  (and (wf-type? t) (memq n '(nn nl))
       (let ([os (outcomes e)])
         (for/and ([x os]) (cond [(eq? x 'rerr) #t] [(eq? x 'null) (eq? n 'nl)]
                                 [else (val-in? x t)])))))

;; predicates (3-valued): outcomes 'T 'F 'U or 'bad
(define (pouts p)
  (define (operands a b kind)
    (for*/list ([x (outcomes a)] [y (outcomes b)])
      (cond [(or (eq? x 'bad) (eq? y 'bad)) 'bad] [(or (eq? x 'null) (eq? y 'null)) 'U]
            [(eq? x 'rerr) 'T] [(eq? y 'rerr) 'T]
            [(cmp-ok? kind x y) 'T] [else 'bad])))
  (match p
    [(list (or '= '<>) a b) (operands a b 'eq)]
    [(list (or '< '<= '> '>=) a b) (operands a b 'ord)]
    [(list 'null-safe-eq a b) (map (lambda (o) (if (eq? o 'U) 'T o)) (operands a b 'eq))]
    [(list (or 'is-null 'not-null) a)
     (let ([os (outcomes a)]) (if (memq 'bad os) '(bad) (if (memq 'null os) '(T F) '(F))))]
    [(list* 'in a es) (if (null? es) '(bad) (append-map (lambda (e) (operands a e 'eq)) es))]
    [(list 'contains e q) (for*/list ([x (outcomes e)] [y (outcomes q)])
                            (cond [(or (eq? x 'bad) (eq? y 'bad)) 'bad] [(or (eq? x 'rerr) (eq? y 'rerr)) 'T]
                                  [(and (txt? x) (txt? y)) 'T] [(and (eq? x 'null) (txt? y)) 'U] [else 'bad]))]
    [(? (lambda (e) (and (expr-ok? e) (andmap (lambda (x) (or (bool? x) (memq x '(null rerr)))) (outcomes e)))))
     (map (lambda (x) (case x [(null) 'U] [(rerr) 'T] [else 'T])) (outcomes p))]
    [(list (or 'exists 'not-exists) r) (if (or (in-rel? r 'tenant) (in-rel? r 'cfg)) '(T) '(bad))]
    [(list* (or 'and 'or) ps) (if (null? ps) '(bad) (append-map pouts ps))]
    [(list 'not q) (pouts q)]
    [_ '(bad)]))
(define (in-pred? p n) (let ([os (pouts p)]) (and (memq n '(nn nl)) (not (memq 'bad os)) (or (eq? n 'nl) (not (memq 'U os))))))

;; claims (2-valued props)
(define (in-prop? p)
  (match p
    [(list (or 'true? 'false? 'unknown?) q) (not (memq 'bad (pouts q)))]
    [(list* (or 'and 'or) ps) (and (pair? ps) (andmap in-prop-elt? ps))]
    [(list 'not q) (in-prop-elt? q)]
    [(list 'implies a b) (and (in-prop-elt? a) (in-prop-elt? b))]
    [(list 'responds s) (in-expr? s 'i64 'nn)]
    [(list 'responds-error e) (and (memq e http-errs) #t)]
    [(list 'reaches k _) (and (memq k '(insert update-present update-dirty soft-delete delete read-one lock emit)) #t)]
    [(list 'unique tb _ _ _) (and (assq tb tables) #t)]
    [(list 'tenant-param p) (and (memq p '(tp)) #t)]
    [(list (or 'forall-row 'exists-row) (? symbol?) tb sp q) (and (assq tb tables) (memq sp '(pre post)) (in-prop-elt? q))]
    [_ #f]))
(define (in-prop-elt? q) (or (in-prop? q) (in-pred? q 'nn) (in-expr? q 'boolean 'nn)))

;; phases
(define (live? i) (or (outside? i) (match i [(list 'in d) (depth? d)] [_ #f])))
(define (outside? i) (and (memq i '(out post)) #t))
;; an end phase post also ends at out (post is out with a commit just made)
(define (ph<= a b) (or (equal? a b) (and (eq? a 'post) (eq? b 'out))))
(define (open? i) (or (live? i) (match i [(list 'err d) (depth? d)] [_ #f])))
(define (depth? d) (match d ['z #t] ['dz #t] [(list 's e) (depth? e)] [_ #f]))
(define (phase? i) (or (open? i) (eq? i 'done)))
(define (expr-ok? e) (not (memq 'bad (outcomes e))))

;; run a statement list from phase i: the set of end phases, or #f (stuck)
(define (run ss i)
  (cond
    [(not (phase? i)) #f]
    [(null? ss) (list i)]
    [(not (pair? ss)) #f]
    [else
     (define r (step (car ss) i))
     (and r (let ([ends (for/list ([j r]) (run (cdr ss) j))]) (and (andmap values ends) (remove-duplicates (append* ends)))))]))
(define (only? ends ok) (and ends (andmap (lambda (j) (ormap (lambda (k) (ph<= j k)) ok)) ends)))
(define (step s i)
  (match s
    [(list 'let (? symbol?) e) (and (live? i) (expr-ok? e) (list i))]
    [(list 'let-port (? symbol?) p _ a) (and (expr-ok? a) (port-has? p 'port-input)
                                            (or (and (outside? i) (port-has? p '(port-phase out)))
                                                (and (live? i) (not (outside? i)) (port-has? p '(port-phase in)))
                                                (and (equal? i '(in (s dz))) (port-has? p '(port-phase out))))
                                            (list i))]
    [(list 'lock (? symbol?) l k) (and (match i [(list 'in _) #t] [_ #f]) (memq l locks) (expr-ok? k) (list i))]
    [(list 'insert (? symbol?) tb (list* 'values vs))
     (and (match i [(list 'in _) #t] [_ #f]) (assq tb tables) (ivals-ok? vs) (list i))]
    [(list 'insert (? symbol?) tb (list* 'values vs) (list* 'on (? symbol?) arm))
     (and (match i [(list 'in _) #t] [_ #f]) (assq tb tables) (ivals-ok? vs)
          (only? (run arm `(err ,(cadr i))) (list 'done i)) (list i))]
    [(list 'swallow (list 'as _) (list 'catches ca) (list* 'defaults ds) ss)
     (and (live? i) (memq ca '(sql throwable)) (andmap (lambda (d) (match d [(list 'default _ e) (expr-ok? e)] [_ #f])) ds)
          (only? (run ss i) (list i)) (list i))]
    [(list 'tx _ ss)
     (define body (match i [(or 'out 'post) '(in (s z))] [(list 'in d) `(in (s ,d))] [_ #f]))
     ;; an outermost tx ends at post (its commit); a nested one where it started
     (and body (let ([ends (run ss body)]) (and (only? ends (list body 'done)) (remove-duplicates (map (lambda (j) (if (eq? j 'done) 'done (if (outside? i) 'post i))) ends)))))]
    [(list (or 'savepoint 'release) _) (and (match i [(list 'in _) #t] [_ #f]) (list i))]
    [(list 'rollback-to _) (match i [(list (or 'in 'err) d) (list `(in ,d))] [_ #f])]
    [(list (or 'when 'unless) c ss) (and (live? i) (in-expr? c 'boolean 'nn) (only? (run ss i) (list i 'done)) (list i))]
    [(list 'if c s1 s2) (and (live? i) (in-expr? c 'boolean 'nn)
                             (let ([a (run s1 i)] [b (run s2 i)]) (and a b (remove-duplicates (append a b)))))]
    [(list* 'fail e _) (and (open? i) (memq e http-errs) '(done))]
    [(list* 'abort _) (and (open? i) '(done))]
    [(list 'respond st b (list* 'headers hs)) (and (open? i) (in-expr? st 'i64 'nn) (expr-ok? b) (headers-ok? hs) '(done))]
    [(list 'emit p _ a (list 'phase 'post-commit))
     (and (expr-ok? a) (port-has? p 'port-post-commit)
          (or (eq? i 'post) (and (equal? i '(in (s dz))) (port-has? p 'port-dry-suppress))) (list i))]
    [(list 'emit p _ a (list 'phase 'legacy-in-tx))
     (and (expr-ok? a) (port-has? p 'port-legacy-in-tx) (match i [(list 'in _) #t] [_ #f]) (list i))]
    [(list 'hook c) (and (in-prop? c) (list i))]
    [(list 'read-one (? symbol?) qc) (and (live? i) (qcall-ok? qc) (list i))]
    ;; G2S-03c: read-page anywhere a read is (a page query call); the DML writes only at (in D),
    ;; their on-arm from (err D) to done or back to (in D)
    [(list 'read-page (? symbol?) qc) (and (live? i) (qcall-ok? qc) (list i))]
    [(list 'dml (? symbol?) w) (and (match i [(list 'in _) #t] [_ #f]) (dml-write-ok? w) (list i))]
    [(list 'dml (? symbol?) w (list* 'on (? symbol?) arm))
     (and (match i [(list 'in _) #t] [_ #f]) (dml-write-ok? w) (only? (run arm `(err ,(cadr i))) (list 'done i)) (list i))]
    [(list 'read-one (? symbol?) qc (list* 'or ss)) (and (live? i) (qcall-ok? qc) (only? (run ss i) '(done)) (list i))]
    [(list* 'decode-vocab (? symbol?) _ l qc _) (and (live? i) (qcall-ok? qc) (for/and ([x (outcomes l)]) (or (txt? x) (eq? x 'rerr))) (list i))]
    ;; helper encodings used by the rules
    [_ #f]))
(define (qcall-ok? qc) (match qc [(list* 'qcall (? symbol?) args) (andmap expr-ok? args)] [_ #f]))
(define (ivals-ok? vs) (andmap (lambda (v) (match v [(list (? symbol?) e) (expr-ok? e)] [_ #f])) vs))
;; G2S-03c reference meanings (DECIDE ruling 2026-12-10; DSL-KERNEL K8, L§8.3, L§11)
;; a DML write: a declared table, a pre-row name, a WHERE predicate that is not stuck (3VL: any
;; N), at least one assign for an update, and column writes that are not stuck
(define (dml-write-ok? w)
  (match w
    [(list 'update k tb (? symbol?) (list 'where p) (list* 'assign as) (list* 'touch vs))
     (and (memq k '(update-present update-dirty)) (assq tb tables) (in-pred? p 'nl) (list? as) (pair? as) (ivals-ok? as)
          (list? vs) (ivals-ok? vs) #t)]
    [(list 'soft-delete tb (? symbol?) (list 'where p) (list* 'touch vs)) (and (assq tb tables) (in-pred? p 'nl) (list? vs) (ivals-ok? vs) #t)]
    [(list 'delete tb (? symbol?) (list 'where p)) (and (assq tb tables) (in-pred? p 'nl) #t)]
    [_ #f]))
;; an order key: a comparable scalar (equality-comparable with itself; NULL allowed), optionally
;; under nulls-low / nulls-high
(define (key-ok? k)
  (match k
    [(list (or 'nulls-low 'nulls-high) e) (sortable? e)]
    [_ (sortable? k)]))
(define (sortable? e)
  (and (expr-ok? e) (for/and ([x (outcomes e)]) (or (memq x '(null rerr)) (and (val? x) (cmp-ok? 'eq x x))))))
;; a keyset: relation, a non-empty key list, an (option cursor) parameter, an integer limit and probe
(define (keyset-ok? t d)
  (match t
    [(list 'keyset r (list* 'order ks) (list 'cursor c) (list 'limit l) (list 'probe p))
     (and (in-rel? r d) (list? ks) (pair? ks) (andmap key-ok? ks)
          (for/and ([x (outcomes c)]) (or (eq? x 'rerr) (cursor-opt? x)))
          (for/and ([x (outcomes l)]) (or (eq? x 'rerr) (int? x)))
          (for/and ([x (outcomes p)]) (or (eq? x 'rerr) (int? x))))]
    [_ #f]))
;; respond headers: named nn values
(define (headers-ok? hs)
  (and (list? hs) (andmap (lambda (h) (match h [(list (? symbol?) e) (and (expr-ok? e) (not (memq 'null (outcomes e))))] [_ #f])) hs)))
;; whole-list encodings that only appear as rule conclusions
(define (run* t i)
  (match t
    [(list 'in-tx ss o rest)
     ;; the body of a tx entered from O runs at O's body phase: out -> (in (s z)), (in d) -> (in (s d));
     ;; the rest runs where the tx ends: post after an outermost one (O = out), else O
     (define body (match o ['out '(in (s z))] [(list 'in d) `(in (s ,d))] [_ #f]))
     (define ends (run* ss i))
     (and ends (let ([rs (for/list ([j ends]) (cond [(eq? j 'done) (run* rest 'done)] [(and body (equal? j body)) (run* rest (if (eq? o 'out) 'post o))] [else #f]))])
                 (and (andmap values rs) (remove-duplicates (append* rs)))))]
    [(list 'splice ss cont) (let ([e (run ss i)]) (and e (let ([rs (map (lambda (j) (run* cont j)) e)]) (and (andmap values rs) (append* rs)))))]
    [(list 'bind-defaults ds rest) (and (list? ds) (andmap (lambda (d) (match d [(list 'default _ e) (expr-ok? e)] [_ #f])) ds) (run* rest i))]
    [(cons (list 'collect-errors v cs) rest)
     (and (list? cs)
          (let ([flat (append* (for/list ([c cs]) (match c [(list* 'check _ ss) ss] [(list* 'then ss) ss] [_ (list 'stuck)])))])
            (run* (append flat rest) i)))]
    [(cons (list 'tx _ ss) rest) (let ([body (match i [(or 'out 'post) '(in (s z))] [(list 'in d) `(in (s ,d))] [_ #f])])
                                   (and body (run* (list 'in-tx ss (if (outside? i) 'out i) rest) body)))]
    [(cons (? pair? s) rest) #:when (memq (car s) '(in-tx splice bind-defaults))
     (let ([e (run* s i)]) (and e (let ([rs (map (lambda (j) (run* rest j)) e)]) (and (andmap values rs) (append* rs)))))]
    [(cons s rest) (let ([e (step s i)]) (and e (let ([rs (map (lambda (j) (run* rest j)) e)]) (and (andmap values rs) (remove-duplicates (append* rs))))))]
    ['() (list i)]
    [_ #f]))

;; relations: closed over the reference tables
(define (in-rel? r d)
  (match r
    [(list 'from tb (? symbol?)) (equal? (cadr (or (assq tb tables) '(_ #f))) d)]
    [(list 'where r p) (and (in-rel? r d) (not (memq 'bad (pouts p))))]
    [(list 'join a b p) (and (in-rel? a d) (in-rel? b d) (not (memq 'bad (pouts p))))]
    [(list 'left-join a (list 'from tb al) p) (and (in-rel? a d) (in-rel? `(from ,tb ,al) d) (not (memq 'bad (pouts p))))]
    [(list* 'select r fs) (and (in-rel? r d) (andmap (lambda (f) (match f [(list _ e) (expr-ok? e)] [_ #f])) fs))]
    [(list 'distinct r) (in-rel? r d)]
    [(list* 'order r ks) (and (in-rel? r d) (list? ks) (pair? ks) (andmap key-ok? ks))]
    [(list 'group r (list* 'keys ks) (list* 'aggs as)) (and (in-rel? r d) (andmap expr-ok? ks) (aggs-ok? as))]
    [_ #f]))
(define (aggs-ok? as)
  (andmap (lambda (a) (match a
                        [(list (? symbol?) (list (or 'max 'min) e)) (let ([os (filter val? (outcomes e))]) (and (expr-ok? e) (andmap (lambda (x) (cmp-ok? 'ord x x)) os)))]
                        [(list (? symbol?) (list 'sum e)) (and (expr-ok? e) (andmap int? (filter val? (outcomes e))))]
                        [(list (? symbol?) (list 'count)) #t]
                        [(list (? symbol?) (list 'count-col e)) (expr-ok? e)]
                        [_ #f])) as))

;; ---------------------------------------------------------------- the membership dispatcher
;; judgment (term type) under substitution -> #t/#f; 'skip when no reference exists for the type
(define (in-judgment? t ty)
  (match ty
    ['live (live? t)] ['open (open? t)]
    ['int-ty (and (int-ty? t) #t)] ['eqable (and (eqable? t) #t)] ['ordable (and (ordable? t) #t)]
    ['http-err (and (memq t http-errs) #t)] ['tenant-param (and (memq t '(tp)) #t)] ['lock-name (and (memq t locks) #t)]
    ['port-post-commit (port-has? t 'port-post-commit)] ['port-dry-suppress (port-has? t 'port-dry-suppress)]
    ['port-legacy-in-tx (port-has? t 'port-legacy-in-tx)] [(list 'port-phase ph) (port-has? t ty)]
    ['port-input (port-has? t 'port-input)]
    [(list 'fsig as b) (and (member (list t as b) fsigs) #t)]
    [(list 'table d) (equal? (cadr (or (assq t tables) '(_ #f))) d)]
    [(list 'expr a n) (in-expr? t a n)]
    [(list (and k (or 'cmp-eq 'cmp-ord)) n)
     (match t [(list 'cmp a b) (let ([os (for*/list ([x (outcomes a)] [y (outcomes b)]) (list x y))])
                                 (and (pair? os)
                                      (for/and ([o os]) (match o [(list x y) (cond [(or (eq? x 'bad) (eq? y 'bad)) #f]
                                                                                  [(or (eq? x 'null) (eq? y 'null)) (eq? n 'nl)]
                                                                                  [(or (eq? x 'rerr) (eq? y 'rerr)) #t]
                                                                                  [else (cmp-ok? (if (eq? k 'cmp-eq) 'eq 'ord) x y)])]))))]
            [_ #f])]
    [(list 'texts c) (and (list? t) (pair? t) (andmap (lambda (e) (in-expr? e `(text ,c) 'nn)) t))]
    ['bools (and (list? t) (pair? t) (andmap (lambda (e) (in-expr? e 'boolean 'nn)) t))]
    [(list 'pred n) (in-pred? t n)]
    [(list 'preds n) (and (list? t) (pair? t) (andmap (lambda (p) (in-pred? p 'nl)) t)
                          (or (eq? n 'nl) (andmap (lambda (p) (in-pred? p 'nn)) t)))]
    [(list 'exprs a) (and (list? t) (pair? t) (andmap (lambda (e) (in-expr? e a 'nl)) t))]
    [(list 'exprs-nn a) (and (list? t) (pair? t) (andmap (lambda (e) (in-expr? e a 'nn)) t))]
    [(list (or 'row 'row-nl) tb) (and (symbol? t) (assq tb tables) #t)]
    [(list 'ins-res tb) (and (symbol? t) (assq tb tables) #t)]
    ;; G2S-03c
    ['dml-res (symbol? t)] ['dml-write (dml-write-ok? t)] ['cursor-ty (eq? t 'cur1)]
    [(list (or 'page 'prow) tb) (and (symbol? t) (assq tb tables) #t)]
    [(list 'page-rows tb) (and (page-rows-term? t) (assq tb tables) #t)]
    [(list 'qpage tb) (and (assq tb tables) (qcall-ok? t))]
    [(list 'keyset-rel d) (keyset-ok? t d)]
    ['order-key (key-ok? t)] ['order-keys (and (list? t) (pair? t) (andmap key-ok? t))]
    ['resp-headers (headers-ok? t)]
    [(list 'res q) (symbol? t)]
    [(list 'ivals tb) (and (list? t) (assq tb tables) (ivals-ok? t))]
    [(list 'qres q) (match t [(list* 'qcall (== q) args) (andmap expr-ok? args)] [_ #f])]
    [(list 'pres ty) (match t [(list 'pcall p _ a) (and (assq p ports) (in-expr? a ty 'nn))] [_ #f])]
    ['prop (in-prop? t)] ['props (and (list? t) (pair? t) (andmap in-prop-elt? t))]
    [(list 'rel d) (in-rel? t d)]
    ['aggs (and (list? t) (aggs-ok? t))]
    ['sel-fields (and (list? t) (andmap (lambda (f) (match f [(list _ e) (expr-ok? e)] [_ #f])) t))]
    ['(exprs-any) (and (list? t) (andmap expr-ok? t))]
    [(list 'stmt i j) (let ([e (and (phase? i) (step t i))]) (and e (pair? e) (andmap (lambda (x) (ph<= x j)) e)))]
    [(list 'stmts i j) (let ([e (and (phase? i) (run* t i))]) (and e (pair? e) (andmap (lambda (x) (ph<= x j)) e)))]
    [_ (if (or (memq ty '(string number verified)) (wf-type? ty) (and (pair? ty) (memq (car ty) '(option patch text))))
           (in-shen-val? t ty)
           'skip)]))

;; ---------------------------------------------------------------- substitution and pools
(define (mvar? x) (and (symbol? x) (regexp-match? #rx"^[A-Z][A-Za-z0-9]*$" (symbol->string x))))
(define (subst x s)
  (cond [(and (mvar? x) (hash-ref s x #f)) => values]
        [(pair? x) (let ([a (subst (car x) s)] [d (subst (cdr x) s)])
                     (if (eq? a 'type) (subst-type d) (cons a d)))]
        [else x]))
(define (subst-type d) d)     ; (type ...) marks an application inside a term: keep the list
(define (strip-type x) (cond [(and (pair? x) (eq? (car x) 'type)) (map strip-type (cdr x))]
                             [(pair? x) (cons (strip-type (car x)) (strip-type (cdr x)))] [else x]))

(define (vars-of x) (cond [(mvar? x) (list x)] [(pair? x) (remove-duplicates (append (vars-of (car x)) (vars-of (cdr x))))] [else '()]))

;; boundary integer domain (KS-2): every admitted width of the construct table, signed and
;; unsigned, its bounds and bounds +-1; every integer literal of a k.lit-in?/k.in? premise of the
;; rules under test, and +-1; 0, +-1, 2, +-(2^61-1), +-2^61
(define (boundary-ints t [rules '()])
  (define bs (for*/list ([w (kernel-ref t 'int-widths)] [s '(signed unsigned)]) (call-with-values (lambda () (range-bounds-ref w s)) list)))
  (define lits
    (remove-duplicates
     (for*/list ([r rules] [p (rule-premises r)]
                 [c (match p
                      [(list 'if (list 'k.lit-in? _ lo hi)) (list lo hi)]
                      [(list 'j (list 'type 'k.in? _ lo hi) 'verified) (list lo hi)]
                      [(list 'hyp hyps _ _) (append* (for/list ([h hyps]) (match h [(list (list 'type 'k.in? _ lo hi) 'verified) (list lo hi)] [_ '()])))]
                      [_ '()])]
                 #:when (exact-integer? c))
       c)))
  (remove-duplicates
   (append (list 0 1 -1 2 lint (- lint) (expt 2 61) (- (expt 2 61)))
           (append* (for/list ([b bs]) (list (car b) (sub1 (car b)) (add1 (car b)) (cadr b) (sub1 (cadr b)) (add1 (cadr b)))))
           (append* (for/list ([c lits]) (list c (sub1 c) (add1 c)))))))

;; sorts of metavariables, from the first type position they occur in
(define (sorts-of r)
  (define h (make-hash))
  (define (note! v s) (unless (hash-ref h v #f) (hash-set! h v s)))
  (define (walk-type ty)
    (match ty
      [(list 'expr a n) (walk-ty a) (note-n! n)]
      [(list (or 'pred 'preds 'cmp-eq 'cmp-ord) n) (note-n! n)]
      [(list (or 'stmt 'stmts) i j) (walk-ph i) (walk-ph j)]
      [(list (or 'in 'err) d) (walk-ph ty)]
      [(list (or 'rel 'table 'keyset-rel) d) (note! d 'db)]
      [(list 'texts c) (note! c 'coll)]
      [(list 'port-phase p) (void)]
      [_ (walk-ty ty)]))
  (define (note-n! n) (when (mvar? n) (note! n 'null)))
  (define (walk-ph p) (match p [(list (or 'in 'err) d) (walk-d d)] [(? mvar?) (note! p 'phase)] [_ (void)]))
  (define (walk-d d) (match d [(list 's e) (walk-d e)] [(? mvar?) (note! d 'depth)] [_ (void)]))
  (define (walk-ty a)
    (match a
      [(? mvar?) (note! a 'type)]
      [(list 'text c) (when (mvar? c) (note! c 'coll))]
      [(list (or 'option 'patch) x) (walk-ty x)]
      [(list (or 'rows 'row 'row-nl 'ivals 'ins-res 'page 'prow 'page-rows 'qpage) x) (when (mvar? x) (note! x 'table))]
      [(list 'rcons f x y) (when (mvar? f) (note! f 'field)) (walk-ty x) (walk-ty y)]
      [(list (or 'qres 'res) q) (when (mvar? q) (note! q 'name))]
      [(list 'fsig (list as ...) b) (for-each walk-ty as) (walk-ty b)]
      [(list (? symbol?) args ...) (for-each walk-ty args)]
      [_ (void)]))
  (define (judg j)
    (match j
      [(list 'j t ty) (walk-type ty) (term-sort! t ty)]
      [(list 'hyp hyps t ty)
       (for ([x hyps]) (when (and (mvar? (car x)) (not (eq? (cadr x) 'verified))) (note! (car x) 'name)) (walk-type (cadr x)))
       (unless (eq? ty 'sequent) (walk-type ty) (term-sort! t ty))]
      [_ (void)]))
  (define (elt-of ty)
    (match ty
      [(list 'preds n) `(pred ,n)] [(list 'exprs-nn a) `(expr ,a nn)] [(list 'texts c) `(expr (text ,c) nn)] ['bools '(expr boolean nn)]
      ['props 'prop] [(list 'exprs a) `(expr ,a nl)] ['order-keys 'order-key] [(list 'stmts i j) '(stmt out out)] ['(exprs-any) '(expr i64 nn)]
      [_ #f]))
  (define (term-sort! t0 ty)
    (define t (strip-type t0))
    (match ty
      [(or 'int-ty 'eqable 'ordable) (walk-ty t)]
      [(or 'live 'open) (walk-ph t)]
      ['cursor-ty (when (mvar? t) (note! t 'ctype))]
      [_ (cond [(mvar? t) (note! t (list 'term ty))]
               [(and (pair? t) (elt-of ty) (not (and (symbol? (car t)) (not (mvar? (car t))))))
                ;; a list pattern [E | Es] at a list type: element and tail sorts
                (let loop ([x t])
                  (cond [(mvar? x) (note! x (list 'term ty))]
                        [(and (pair? x) (symbol? (car x)) (not (mvar? (car x)))) (void)]   ; a constant head: a compound tail
                        [(pair? x) (when (mvar? (car x)) (note! (car x) (list 'term (elt-of ty)))) (loop (cdr x))]
                        [else (void)]))]
               [else (void)])]))
  ;; a metavariable judged `: cursor-ty` ranges over cursor types (G2S-03c), wherever it first occurs
  (for ([p (rule-premises r)]) (match p [(list 'j (? mvar? v) 'cursor-ty) (note! v 'ctype)] [_ (void)]))
  (for ([p (rule-premises r)]) (judg p))
  (judg (rule-concl r))
  (for ([p (rule-premises r)]) (match p [(list 'if c) (for ([v (vars-of c)]) (unless (hash-ref h v #f) (hash-set! h v 'side)))] [_ (void)]))
  ;; remaining variables occur only inside conclusion/premise terms
  (for ([v (vars-of (list (rule-premises r) (rule-concl r)))]) (unless (hash-ref h v #f) (hash-set! h v (guess-sort v r))))
  h)
(define (guess-sort v r)
  (define s (symbol->string v))
  (cond [(member s '("Ss" "Rest" "S1" "S2" "Or" "Arm" "Cont" "Ts")) 'stmts]
        [(member s '("O")) 'phase]
        [(member s '("S")) '(term (stmt out out))]
        [(member s '("Es" "Ps" "As" "Fs" "Vs" "Ks" "Cs" "Ds" "Args")) 'list]
        [(member s '("X" "N" "F" "Tag" "L" "G" "K" "W" "Op" "Q" "V" "H")) 'name]
        [else 'term]))

(define (side-vars r) (remove-duplicates (append-map (lambda (p) (match p [(list 'if c) (vars-of c)] [_ '()])) (rule-premises r))))

(define current-side-consts (make-parameter '()))
(define (pool sort ints side?)
  (define base-types '(i64 boolean r8s (option i64) (text utf8mb4_bin) unit rnil (rcons f i64 rnil)))
  (match sort
    ['null '(nn nl)]
    ['phase '(out post (in z) (in (s z)) (in (s dz)) (err z) done)]
    ['depth '(z (s z) dz)]
    ['ctype '(cur1 i64 boolean)]
    ['db '(tenant cfg)]
    ['coll (if side? (append colls '(bogus_ci)) colls)]
    ['type (if side? (append base-types '(bogus (text bogus_ci))) base-types)]
    ['field '(f g)]
    ['table '(issue cfgt nott)]
    ['side (append (current-side-consts) '(bogus) colls '(bogus_ci) ints '((k.i64 536870912 0) (k.i64 0 5) "a"))]
    [_ #f]))

(define (expr-pool ints)
  '((lit 1) (lit 200) (lit 2147483648) (lit true) (lit-text "a") (i64 "x") (none) (some (lit 1)) (unit)
    (div (lit 1) (lit 0)) (if (lit true) (lit 1) (lit-text "a")) (record (f (lit 1))) (zork)))
(define (pred-pool) '((= (lit 1) (lit 2)) (= (div (lit 1) (lit 0)) (lit 1)) (is-null (lit 1)) (is-null (div (lit 1) (lit 0)))
                      (= (lit 1) (lit-text "a")) (true? (= (lit 1) (lit 1))) (zork)))
(define stmt-atom-list
  '((let x (lit 1)) (let x (zork)) (insert x issue (values (c (lit 1)))) (respond (lit 201) (lit 1) (headers))
    (fail lock-busy) (emit ppost op (unit) (phase post-commit)) (emit plegacy op (unit) (phase legacy-in-tx))
    (emit pdry op (unit) (phase post-commit)) (lock g lk (lit 1)) (tx (envs) ()) (rollback-to sp)
    (let-port x pin op (unit)) (let-port x peff op (unit)) (hook (true? (= (lit 1) (lit 1))))))
(define (stmt-atoms) stmt-atom-list)
(define (stmt-pool)
  (define atoms stmt-atom-list)
  (append (list '()) (map list atoms)
          '(((let x (lit 1)) (respond (lit 201) (lit 1) (headers))) ((insert x issue (values)) (fail lock-busy))
            ((rollback-to sp) (let x (lit 1))) ((fail lock-busy) (respond (lit 201) (lit 1) (headers))) ((tx (envs) ((insert x issue (values)))) (respond (lit 201) (lit 1) (headers))))))
(define (rel-pool) '((from issue i) (from cfgt c) (where (from issue i) (zork)) (where (from issue i) (= (lit 1) (lit 1)))))
(define (prop-pool) (append (pred-pool) '((responds (lit 201)) (responds (lit true)) (responds-error lock-busy) (responds-error nope))))

(define (term-pool sort ints)
  (match sort
    [(list 'term (list 'expr _ _)) (expr-pool ints)]
    [(list 'term (list (or 'pred) _)) (pred-pool)]
    [(list 'term (list 'stmt _ _)) (stmt-atoms)]
    [(list 'term (list 'stmts _ _)) (stmt-pool)]
    [(list 'term (list (or 'qres 'qpage) _)) '((qcall x (lit 1)) (qcall x (zork)) (qcall y) (lit 1))]
    [(list 'term 'dml-write)
     '((delete issue x (where (= (lit 1) (lit 1)))) (delete nott x (where (= (lit 1) (lit 1)))) (delete issue x (where (zork)))
       (soft-delete issue x (where (= (lit 1) (lit 1))) (touch)) (soft-delete issue x (where (= (lit 1) (lit 1))) (touch (c (zork))))
       (update update-present issue x (where (= (lit 1) (lit 1))) (assign (c (lit 1))) (touch))
       (update update-present issue x (where (= (lit 1) (lit 1))) (assign) (touch)) (lit 1))]
    [(list 'term (list 'page-rows _)) '((dot x rows) (dot x next) (dot (lit 1) rows) (lit 1))]
    [(list 'term 'order-key) '((lit 1) (nulls-low (lit 1)) (nulls-mid (lit 1)) (record (f (lit 1))) (zork))]
    [(list 'term 'order-keys) '(((lit 1)) ((nulls-low (lit 1)) (lit 2)) () ((zork)) ((nulls-mid (lit 1))))]
    [(list 'term 'resp-headers) '(() ((link (lit 1))) ((link (zork))) ((link (div (lit 1) (lit 0)))) ((lit 1)))]
    [(list 'term (list 'ivals _)) '(() ((c (lit 1))) ((c (zork))) ((lit 1)))]
    [(list 'term (list 'pres _)) '((pcall ppost x (unit)) (pcall nope x (unit)) (pcall ppost x (zork)))]
    [(list 'term (list 'rel _)) (rel-pool)]
    [(list 'term (or 'prop)) (prop-pool)]
    [(list 'term (list (or 'preds 'texts 'exprs 'exprs-nn) _)) (append (map list (pred-pool)) (map list (expr-pool '(1))) '(()))]
    [(list 'term (or 'bools 'props 'aggs 'sel-fields '(exprs-any)))
     (append '(() ((lit true)) ((lit 1)) ((f (count))) ((f (max (lit true)))) ((f (lit 1)))) (map list (prop-pool)))]
    [(list 'term (list (or 'table 'port-phase) _)) '(issue cfgt pin ppost peff)]
    [(list 'term (or 'http-err 'lock-name 'port-post-commit 'port-dry-suppress 'port-legacy-in-tx 'port-input 'tenant-param)) '(lock-busy nope lk pin ppost pdry plegacy psupp peff tp)]
    [(list 'term (list 'fsig _ _)) '(f1 f2 f3 f4 nope)]
    [(list 'term (or 'string)) '("a" "" "9" 1 true)]
    [(list 'term ty) (append ints (list "a" 'true 'false '(none) '(some 1) '(some "a") '(k.i64 536870912 0) '(k.i64 -1 0) '(k.i64 0 5) '(k.i64 0 1) '(txt utf8mb4_bin "a") '(txt bogus_ci "a")))]
    ['stmts (stmt-pool)]
    ['list (append '(() ((lit 1)) ((f (lit 1))) ((lit true) (lit false))) (list (list (car (pred-pool)))))]
    ['name '(x)]
    [_ (expr-pool '(1 0))]))

;; ---------------------------------------------------------------- obligations
(define (holds? j s)
  (match j
    [(list 'if c) (side-holds? (strip-type (subst c s)))]
    [(list 'j t ty) (in-judgment? (strip-type (subst t s)) (strip-type (subst ty s)))]
    [(list 'hyp hyps t ty) (in-judgment? (strip-type (subst t s)) (strip-type (subst ty s)))]))
(define (side-holds? c)
  (match c
    [(list 'element? x (list* xs)) (and (member x xs) #t)]
    [(list 'k.lit-in? x lo hi) (and (exact-integer? x) (<= lo x hi))]
    [(list 'k.coll-known? c) (and (memq c colls) #t)]
    [_ #f]))
(define (k-in-holds? t s) ; (k.in? X lo hi) : verified
  (match (strip-type (subst t s)) [(list 'k.in? x lo hi) (and (or (exact-integer? x) (match x [(list 'k.i64 (? exact-integer?) (? exact-integer?)) #t] [_ #f]))
                                                              (<= lo (limb->int x) hi))] [_ #f]))


;; KS-1 mutants of a rule: each premise dropped (right rules); for a left (elimination) rule,
;; each literal bound of its verified hypothesis narrowed by one (a narrower elimination claims
;; too much about every member)
(define (ks1-mutants r)
  (case (rule-kind r)
    [(left)
     (append*
      (for/list ([p (rule-premises r)] [i (in-naturals)] #:when (eq? (car p) 'hyp))
        (append*
         (for/list ([h (cadr p)] [j (in-naturals)] #:when (eq? (cadr h) 'verified))
           (match (car h)
             [(list 'type 'k.in? x lo hi)
              (for/list ([b (list (list (add1 lo) hi) (list lo (sub1 hi)))] [tag '("lo+1" "hi-1")])
                (define h2 (list (list* 'type 'k.in? x b) 'verified))
                (define p2 (list 'hyp (list-set (cadr p) j h2) (caddr p) (cadddr p)))
                (cons (format "verified ~a" tag) (struct-copy rule r [premises (list-set (rule-premises r) i p2)])))]
             [_ '()])))))]
    [else (for/list ([k (in-range (length (rule-premises r)))])
            (cons (format "premise ~a" k)
                  (struct-copy rule r [premises (for/list ([p (rule-premises r)] [i (in-naturals)] #:unless (= i k)) p)])))]))
;; -> (values status counterexample instances) ; status 'ok | 'fail | 'skip
(define (obligation-holds? r ints #:drop [drop #f] #:orig [orig r])
  (define prems (for/list ([p (rule-premises r)] [k (in-naturals)] #:unless (eqv? k drop)) p))
  ;; sorts and side-condition variables come from the original rule, so a mutant is enumerated
  ;; over the same domain as the rule it weakens
  (define sorts (sorts-of orig))
  (define sv (side-vars orig))
  (define vs (sort (hash-keys sorts) symbol<?))
  (define consts (remove-duplicates (append* (for/list ([p (rule-premises orig)]) (match p [(list 'if (list 'element? _ (? list? xs))) xs] [_ '()])))))
  (define pools (parameterize ([current-side-consts consts])
                  (for/list ([v vs]) (let ([s (hash-ref sorts v)]) (or (pool s ints (memq v sv)) (term-pool s ints))))))
  (define n (for/product ([p pools]) (length p)))
  (define concl (rule-concl r))
  (define (prem-ok? p s)
    (match p
      [(list 'j t 'verified) (k-in-holds? t s)]
      [(list 'hyp hyps t ty) (in-judgment? (strip-type (subst t s)) (strip-type (subst ty s)))]
      [_ (holds? p s)]))
  (cond
    [(eq? (rule-kind r) 'left)
     ;; X : C >> P  from  X : A, ... >> P : every x in C satisfies every hypothesis of the premise
     (match-define (list 'hyp (list (list x cty)) _ _) concl)
     (define dom (term-pool '(term number) ints))
     (define bad (for/first ([v dom] #:when (eq? #t (in-judgment? v cty))
                             #:unless (for/and ([p prems]) (match p
                                                              [(list 'hyp hyps _ _)
                                                               (for/and ([h hyps]) (define s (hash x v))
                                                                 (if (eq? (cadr h) 'verified) (k-in-holds? (car h) s) (eq? #t (in-judgment? v (cadr h)))))]
                                                              [_ #t])))
                   v))
     (values (if bad 'fail 'ok) bad (length dom))]
    [else (enumerate r prems vs pools concl prem-ok?)]))

;; Premise-first enumeration with backtracking: the variables of premise 1 are bound and premise 1
;; is tested before premise 2's variables are bound, and so on; the conclusion's remaining variables
;; come last. Every assignment of the full product that satisfies all premises is reached (pruning
;; only cuts subtrees whose bound premises already fail), so the obligation is exhaustive over the
;; pools. A node budget turns a runaway rule into `skip` (red), never into a pass.
(define node-budget 50000000)
(define (enumerate r prems vs pools concl prem-ok?)
  (define pool-of (for/hash ([v vs] [p pools]) (values v p)))
  (define-values (concl-t concl-ty) (match concl [(list 'j t ty) (values t ty)]))
  (define steps
    (let loop ([ps prems] [bound '()] [acc '()])
      (cond
        [(null? ps)
         (define rest (for/list ([v vs] #:unless (memq v bound)) (list 'var v)))
         (append (reverse acc) rest)]
        [else
         (define new (for/list ([v (vars-of (car ps))] #:when (and (hash-ref pool-of v #f) (not (memq v bound)))) v))
         (loop (cdr ps) (append new bound) (cons (list 'check (car ps)) (append (reverse (map (lambda (v) (list 'var v)) new)) acc)))])))
  (define n (for/product ([p pools]) (length p)))
  (define nodes 0)
  (let/ec k
    (define seen 0)
    (let loop ([st steps] [s (hash)])
      (set! nodes (add1 nodes))
      (when (> nodes node-budget) (k 'skip (format "node budget ~a exceeded" node-budget) n))
      (cond
        [(null? st)
         (set! seen (add1 seen))
         (define c (in-judgment? (strip-type (subst concl-t s)) (strip-type (subst concl-ty s))))
         (when (eq? c 'skip) (k 'skip (format "no in-T? for ~s" concl-ty) n))
         (unless c (k 'fail (for/list ([(a b) s]) (list a b)) n))]
        [(eq? (car (car st)) 'var)
         (define v (cadr (car st)))
         (for ([x (hash-ref pool-of v)]) (loop (cdr st) (hash-set s v x)))]
        [else (when (eq? #t (prem-ok? (cadr (car st)) s)) (loop (cdr st) s))]))
    (values (if (zero? seen) 'vacuous 'ok) #f n)))

;; ---------------------------------------------------------------- driver
(define (check-files kernel-files gen-files #:out [out (current-output-port)])
  (define t (read-table))
  ;; reference range types for the enumeration: every T-RANGE width/signedness of the construct
  ;; table gets a reference type (bounds from range-bounds-ref, not from the generator)
  (hash-clear! range-types)
  (hash-set! range-types 'r8 (call-with-values (lambda () (range-bounds-ref 8 'signed)) cons))
  ;; the generated instances under test: one T-RANGE type per admitted width and signedness, and
  ;; one T-NEW over a refined range, through the real generator (g2s-decl.rkt -> g2s-gen.rkt)
  (define ref-forms
    (append
     (for*/list ([w (kernel-ref t 'int-widths)] [sg '(signed unsigned)])
       (define name (string->symbol (format "r~a~a" w (if (eq? sg 'signed) "s" "u"))))
       (define-values (lo hi) (range-bounds-ref w sg))
       (hash-set! range-types name (cons lo hi))
       (list 'type name (list 'int w sg)))
     (list '(type uidr (newtype (int 32 signed (min 1)))))))
  (hash-set! range-types 'uidr (cons 1 (sub1 (expt 2 31))))
  (define gen-text (string->bytes/utf-8 (decl-text t (module-decls ref-forms))))
  ;; and the G2S-01 n-ary call schemata (arity 1..call-max-arity), through the real generator,
  ;; against the reference signature table fsigs
  (define schemata-text (string->bytes/utf-8 (shen-schemata t)))
  (define rules0 (append* (parse-datatypes gen-text) (parse-datatypes schemata-text)
                          (for/list ([f (append kernel-files gen-files)]) (parse-datatypes (file->bytes f)))))
  (define ints (boundary-ints t rules0))
  (define wf (wf-check rules0))
  ;; a double-line rule P1..Pn ==== C is also an elimination: from C every Pi; each direction is
  ;; an obligation (and gets KS-1). A premise that is not a plain judgment has no reverse
  ;; obligation and is reported as a skip (red).
  (define rev-skips '())
  (define rules
    (append rules0
            (append*
             (for/list ([r rules0] #:when (eq? (rule-kind r) 'double))
               (for/list ([p (rule-premises r)] [k (in-naturals)]
                          #:when (or (eq? (car p) 'j) (begin (set! rev-skips (cons (format "~a premise ~a" (rule-text r) k) rev-skips)) #f)))
                 (struct-copy rule r [premises (list (rule-concl r))] [concl p] [kind 'right]
                              [text (format "~a<=elim#~a" (rule-text r) k)]))))))
  (for ([e wf]) (fprintf out "WF-FAIL ~a\n" e))
  (define fails 0) (define skips (length rev-skips)) (define vac 0) (define ks1-killed 0) (define ks1-live '())
  (for ([s rev-skips]) (fprintf out "OBL-SKIP ~a: no reverse obligation for a double-line rule\n" s))
  (for ([r rules])
    (define-values (st cx n) (obligation-holds? r ints))
    (case st
      [(fail) (set! fails (add1 fails)) (fprintf out "OBL-FAIL ~a counterexample ~s\n" (rule-text r) cx)]
      [(skip) (set! skips (add1 skips)) (fprintf out "OBL-SKIP ~a ~a\n" (rule-text r) cx)]
      [(vacuous) (set! vac (add1 vac)) (fprintf out "OBL-VACUOUS ~a (no instance satisfies the premises)\n" (rule-text r))]
      [else (void)])
    (when (eq? st 'ok)
      (for ([m (ks1-mutants r)])
        (define-values (st2 cx2 n2) (obligation-holds? (cdr m) ints #:orig r))
        (if (eq? st2 'fail)
            (set! ks1-killed (add1 ks1-killed))
            (set! ks1-live (cons (format "~a ~a" (rule-text r) (car m)) ks1-live))))))
  (fprintf out "kernel-sound: rules=~a wf-errors=~a obligation-fail=~a skip=~a vacuous=~a ks1-killed=~a ks1-survivors=~a ints=~a\n"
           (length rules) (length wf) fails skips vac ks1-killed (length ks1-live) (length ints))
  (for ([s (reverse ks1-live)]) (fprintf out "KS1-SURVIVOR ~a\n" s))
  (values (length rules) (length wf) fails skips vac ks1-killed (reverse ks1-live)))

(module+ main
  (define args (vector->list (current-command-line-arguments)))
  (define-values (k g) (let-values ([(a b) (splitf-at args (lambda (x) (not (equal? x "--"))))]) (values a (if (pair? b) (cdr b) '()))))
  (define-values (n wf fails skips vac killed live) (check-files k g))
  (exit (if (and (zero? wf) (zero? fails) (zero? skips) (zero? vac) (null? live)) 0 1)))

(module+ test
  (require rackunit)
  (define (rules-of s) (parse-datatypes (string->bytes/utf-8 s)))
  ;; G-1: a guard whose bound is (i64 "...") is not the canonical literal guard
  (check-true (pair? (wf-check (rules-of "(datatype g1\n  X : i64; (k.in? X (i64 \"1\") 5) : verified;\n  ______\n  X : g1t;)"))))
  (check-equal? (wf-check (rules-of "(datatype g0\n  X : i64; (k.in? X 1 5) : verified;\n  ______\n  X : g0t;)")) '())
  ;; side conditions other than element?, k.lit-in?, k.coll-known? are rejected
  (check-true (pair? (wf-check (rules-of "(datatype s1\n  if (foo? X)\n  ____\n  X : s1t;)"))))
  ;; a left-rule cycle is rejected
  (check-true (pair? (wf-check (rules-of "(datatype c1\n  X : b >> P;\n  ____\n  X : a >> P;\n\n  X : a >> P;\n  ____\n  X : b >> P;)"))))
  ;; the shipped kernel is green, and KS-2 (an off-by-one T-RANGE literal bound) is caught by the
  ;; boundary domain: 2147483648 satisfies the widened side condition but is not a 32-bit signed int
  (define-runtime-path kdir "../../lang/shen/kernel")
  (define o (open-output-string))
  (define-values (n wf fails skips vac killed live)
    (check-files (list (build-path kdir "values.shen") (build-path kdir "terms.shen")) '() #:out o))
  (check-equal? (list wf fails skips vac (length live)) '(0 0 0 0 0) (get-output-string o))
  (check-true (> killed 300))
  ;; the call schemata of every arity are among the enumerated rules, and the double-line rules
  ;; are checked in the elimination direction too
  (check-true (>= n (+ 242 4 2)) "kernel + generated + 4 call schemata + 2 double-rule eliminations")
  (define (sound-of txt)
    (define f (make-temporary-file "ks-~a.shen"))
    (call-with-output-file f #:exists 'truncate (lambda (p) (void (write-string txt p))))
    (define-values (n* wf* fails* skips* vac* killed* live*) (check-files (list f) '() #:out (open-output-nowhere)))
    (list fails* skips* vac* (length live*)))
  ;; the shipped call schemata alone (the generated text is always added): green
  (check-equal? (sound-of "") '(0 0 0 0))
  ;; a call schema admitting a nullable argument is unsound
  (check-true (positive? (car (sound-of "(datatype bad-call\n  F : (fsig (A1) B); X1 : (expr A1 nl);\n  ______\n  [call F X1] : (expr B nn);)"))))
  ;; sound as an introduction, unsound as an elimination: some 200 is an (option i64), 200 is no r8s
  (check-true (positive? (car (sound-of "(datatype bad-double\n  X : r8s;\n  =====\n  [some X] : (option i64);)"))))
  (define tmp (make-temporary-file "ks2-~a.shen"))
  (call-with-output-file tmp #:exists 'truncate
    (lambda (p) (void (write-string "(datatype r32s\n  if (k.lit-in? X -2147483648 2147483648)\n  ________\n  X : r32s;)" p))))
  (define-values (n2 wf2 fails2 skips2 vac2 killed2 live2) (check-files (list tmp) '() #:out (open-output-nowhere)))
  (check-true (positive? fails2))
  (check-true (and (memv (expt 2 31) (boundary-ints (read-table))) (memv (sub1 (expt 2 31)) (boundary-ints (read-table)))
                   (memv (expt 2 61) (boundary-ints (read-table))) (memv (- (sub1 (expt 2 61))) (boundary-ints (read-table))) #t)))
