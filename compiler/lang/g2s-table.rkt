#lang racket/base
;; G2S construct table: reader and structural validator (G2S-01; G2S-DESIGN §1.4, §2.3).
;; tcb-report class: support. It reads lang/g2s-constructs.rktd (reviewed data) and checks
;; the table's own shape: row ids, the citation grammar, status consistency, the operator
;; availability section and the canonical S-IR section. Bidirectional coverage against the
;; ratified sources is g2s-coverage.rkt; the generators are g2s-gen.rkt.
;;
;; Also exported for the lint (G2S-02) and the readers (G2S-04a):
;;   draft-gate-violations  CV-2: a PROPOSED construct used in a module not marked (draft)
;;   status-gate-violations ST-1 (G2-DAG-PG erratum E-8): a `later` or `deferred` construct used
;;                          anywhere in a module; dsl-read rejects the module (its mutant is
;;                          checks/mutants/ST-1.patch, killed by g2s-kx.rkt --suite core)
;;   sir-canonical          the canonical S-IR normal form of the table's canonical-sir section
;; G2S-04a: dsl-read.rkt (class checked, the start of the meaning) canonicalizes every S-IR form with
;; sir-canonical, so this function is on the meaning path; G-READ covers it (the Shen reader
;; canonicalizes with printer.shen, independently), as do the printer differential and PR-1.
(require racket/list racket/string racket/runtime-path)
(provide (struct-out row) (struct-out table)
         default-table-path read-table read-table-datum table-problems
         cite-ok? row-by-id rows-with-head proposed-heads defn-admissible?
         draft-gate-violations unavailable-statuses status-gate-violations sir-canonical kernel-ref)

(define-runtime-path default-table-path "../../lang/g2s-constructs.rktd")

;; erratum: #f or a symbol E1..E10; notes: list of strings; ctor?: boolean
(struct row (id head ctx ksec cite status erratum notes ctor?) #:transparent)
;; operators: the (op ...) entries; banned: the banned-in-defn heads
(struct table (language sources kernel rows operators banned canonical items) #:transparent)

;; Read exactly one datum, with no reader extensions.
(define (read-table-datum [path default-table-path])
  (call-with-input-file path
    (lambda (in)
      (parameterize ([read-accept-reader #f] [read-accept-lang #f] [read-accept-compiled #f])
        (define d (read in))
        (unless (eof-object? (read in))
          (error 'g2s-table "~a: more than one datum" path))
        d))))

(define (section d key)
  (define s (assq key (cdr d)))
  (unless s (error 'g2s-table "missing section ~a" key))
  (cdr s))

(define (parse-row r)
  (unless (and (list? r) (>= (length r) 7) (eq? (car r) 'row))
    (error 'g2s-table "malformed row: ~s" r))
  (define-values (id head ctx ksec cite status) (apply values (take (cdr r) 6)))
  (define extra (drop r 7))
  (define (tagged t) (filter (lambda (x) (and (pair? x) (eq? (car x) t))) extra))
  (for ([x extra])
    (unless (and (pair? x) (memq (car x) '(erratum note ctor)))
      (error 'g2s-table "row ~a: unknown extra ~s" id x)))
  (define errs (tagged 'erratum))
  (row id head ctx ksec cite status
       (and (pair? errs) (cadr (car errs)))
       (map cadr (tagged 'note))
       (pair? (tagged 'ctor))))

(define (datum->table d)
  (unless (and (pair? d) (eq? (car d) 'g2s-constructs))
    (error 'g2s-table "not a g2s-constructs table"))
  (table (section d 'language)
         (section d 'sources)
         (section d 'kernel)
         (map parse-row (section d 'rows))
         (filter (lambda (o) (and (pair? o) (eq? (car o) 'op))) (section d 'operators))
         (let ([b (assq 'banned-in-defn (section d 'operators))])
           (if b (cdr b) (error 'g2s-table "operators: missing banned-in-defn")))
         (section d 'canonical-sir)
         (section d 'ratified)))

(define (read-table [path default-table-path]) (datum->table (read-table-datum path)))

(define (kernel-ref t key)
  (define e (assq key (table-kernel t)))
  (unless e (error 'g2s-table "kernel constant ~a missing" key))
  (cdr e))

;; ---- citation grammar (G2S-DAG G2S-01; G2S-DESIGN §1.4) ----
(define cite-patterns
  (list #px"^[LD]§[0-9]+(\\.[0-9]+)?$"
        #px"^A([1-9]|10)$"
        #px"^R-g2s: G2S-DESIGN §[0-9]+(\\.[0-9]+)?$"
        #px"^PROPOSED: (D-OPEN|R-OPEN) [0-9]+$"
        #px"^PROPOSED: rev2-§O [0-9]+$"))
(define (cite-ok? c) (and (string? c) (ormap (lambda (p) (regexp-match? p c)) cite-patterns)))
(define (cite-class c)
  (cond [(regexp-match? #px"^PROPOSED: " c) 'proposed]
        [(regexp-match? #px"^R-g2s: " c) 'r-g2s]
        [else 'anchor]))
(define errata '(E1 E2 E3 E4 E5 E6 E7 E8 E9 E10))
(define ksecs '("K0" "K1" "K2" "K3" "K4" "K5" "K6" "K7" "K8" "K9" "K10" "K11"))

;; Status follows the citation: PROPOSED <=> proposed; R-g2s => r-g2s; an anchor with an
;; erratum => erratum; an anchor alone => ratified, later or deferred.
(define (status-problem r)
  (define c (row-cite r))
  (define s (row-status r))
  (define e (row-erratum r))
  (case (cite-class c)
    [(proposed) (and (not (eq? s 'proposed)) "a PROPOSED citation needs status proposed")]
    [(r-g2s) (cond [(not (eq? s 'r-g2s)) "an R-g2s citation needs status r-g2s"]
                   [e "an R-g2s row carries no erratum"]
                   [else #f])]
    [else (cond [e (and (not (eq? s 'erratum)) "an anchor with an erratum needs status erratum")]
                [(memq s '(ratified later deferred)) #f]
                [else "an anchor without an erratum needs status ratified, later or deferred"])]))

(define form-ctxs '(top stmt expr pred rel agg dml claim call defn))
(define (id-of ctx head) (string->symbol (format "~a:~a" ctx head)))

(define (row-by-id t id) (findf (lambda (r) (eq? (row-id r) id)) (table-rows t)))
(define (rows-with-head t h) (filter (lambda (r) (eq? (row-head r) h)) (table-rows t)))

(define (kir-field op) (cadr (assq 'kir (cddr op))))
(define (qir-field op) (cadr (assq 'qir (cddr op))))

;; Structural problems: a list of strings, empty when the table is well formed.
(define (table-problems t)
  (define out '())
  (define (bad fmt . args) (set! out (cons (apply format fmt args) out)))
  (unless (equal? (table-language t) '(g2s 1)) (bad "language is ~s, want (g2s 1)" (table-language t)))
  (define rows (table-rows t))
  (let loop ([seen (hash)] [rs rows])
    (unless (null? rs)
      (define r (car rs))
      (define id (row-id r))
      (cond [(hash-ref seen id #f) (bad "DUPLICATE row id ~a" id) (loop seen (cdr rs))]
            [else (loop (hash-set seen id #t) (cdr rs))])))
  (for ([r rows])
    (define id (row-id r))
    (unless (and (symbol? (row-head r)) (symbol? (row-ctx r)) (symbol? id))
      (bad "row ~s: id, head and ctx must be symbols" id))
    (unless (or (eq? (row-head r) '-) (eq? id (id-of (row-ctx r) (row-head r))))
      (bad "row ~a: id must be ~a" id (id-of (row-ctx r) (row-head r))))
    (unless (member (row-ksec r) ksecs) (bad "row ~a: unknown DSL-KERNEL section ~s" id (row-ksec r)))
    (cond [(not (cite-ok? (row-cite r)))
           (bad "BAD CITATION row ~a: ~s is none of L§n D§n An, \"R-g2s: G2S-DESIGN §n\", PROPOSED: <namespaced OPEN>"
                id (row-cite r))]
          [(status-problem r) => (lambda (m) (bad "STATUS row ~a: ~a" id m))])
    (when (and (row-erratum r) (not (memq (row-erratum r) errata)))
      (bad "row ~a: unknown erratum ~s" id (row-erratum r))))
  ;; operators: every head is an expr/pred row; kir/qir fields well formed; sugar targets exist
  (define op-heads (map cadr (table-operators t)))
  (for ([op (table-operators t)])
    (define h (cadr op))
    (unless (ormap (lambda (r) (memq (row-ctx r) '(expr pred))) (rows-with-head t h))
      (bad "operator ~a has no expr/pred row" h))
    (define k (kir-field op))
    (unless (or (eq? k 'no)
                (and (pair? k) (eq? (car k) 'prim) (string? (cadr k)))
                (and (pair? k) (eq? (car k) 'ratified) (symbol? (cadr k)))
                (equal? k '(inline subst))
                (and (pair? k) (eq? (car k) 'sugar) (memq (cadr k) op-heads)))
      (bad "operator ~a: bad kir availability ~s" h k))
    (unless (memq (qir-field op) '(yes no)) (bad "operator ~a: bad qir availability" h))
    (when (and (memq h (table-banned t)) (not (eq? k 'no)))
      (bad "operator ~a is banned in defn but carries K-IR availability" h)))
  (let ([d (check-duplicates op-heads)]) (when d (bad "operator ~a listed twice" d)))
  ;; canonical S-IR section
  (define cs (table-canonical t))
  (define (cs-ref k) (let ([e (assq k cs)]) (if e (cdr e) (begin (bad "canonical-sir: missing ~a" k) '()))))
  (for ([h (cs-ref 'flat-nary)])
    (unless (pair? (rows-with-head t h)) (bad "canonical-sir: flat-nary head ~a has no row" h)))
  (for ([h (cs-ref 'nested-let)])
    (unless (pair? (rows-with-head t h)) (bad "canonical-sir: nested-let head ~a has no row" h)))
  ;; Shen rewrites these heads in form positions before a DSL macro sees them; a port kind
  ;; value such as (kind append) is an atom, not a head, so value contexts are exempt.
  (for ([h (cs-ref 'not-heads)])
    (when (ormap (lambda (r) (memq (row-ctx r) form-ctxs)) (rows-with-head t h))
      (bad "canonical-sir: ~a is a Shen macro head and may not be a DSL head" h)))
  (when (null? (filter row-ctor? rows)) (bad "no constructor rows (ctor)"))
  (reverse out))

;; Heads whose rows are PROPOSED and that head a statement-level form. Using one outside a
;; (draft) module is the CV-2 violation.
(define (proposed-heads t)
  (sort (remove-duplicates
         (for/list ([r (table-rows t)]
                    #:when (and (eq? (row-status r) 'proposed) (memq (row-ctx r) '(stmt top swallow))))
           (row-head r)))
        symbol<?))

;; A defn body may use an operator iff the operators section gives it K-IR availability.
(define (defn-admissible? t h)
  (define op (findf (lambda (o) (eq? (cadr o) h)) (table-operators t)))
  (and op (not (memq h (table-banned t))) (not (eq? (kir-field op) 'no))))

;; CV-2. forms: the module's top-level forms as s-expressions. A module is a draft iff its
;; spec-module form carries a (draft) clause. Returns the offending heads, in walk order.
(define (draft-gate-violations t forms)
  (define draft?
    (for/or ([f forms])
      (and (pair? f) (eq? (car f) 'spec-module)
           (for/or ([c (cdr f)]) (equal? c '(draft))))))
  (define heads (proposed-heads t))
  (define found '())
  (let walk ([x forms])
    (when (pair? x)
      (when (and (symbol? (car x)) (memq (car x) heads)) (set! found (cons (car x) found)))
      (for-each walk (if (list? x) x (list (car x) (cdr x))))))
  (if draft? '() (reverse found)))

;; ST-1 (G2-DAG-PG erratum E-8). A `later` or `deferred` row names a construct the table lists but
;; does not admit. forms: S-IR or source forms. A row is used when
;;   - its CTX is a form context and some list anywhere is headed by HEAD (no admitted row of a form
;;     context shares HEAD), or
;;   - its CTX is a clause or value context and some list headed by CTX holds HEAD as an item or as
;;     the head of an item (e.g. simulate in (dry-run simulate), bad-json in (json-extract ...)).
;; Returns the offending rows as (ID STATUS), in walk order, each once.
(define unavailable-statuses '(later deferred))
(define (status-gate-violations t forms)
  (define (gated? r) (memq (row-status r) unavailable-statuses))
  (define (form-ctx? r) (memq (row-ctx r) form-ctxs))
  (define admitted-form-heads
    (for/list ([r (table-rows t)] #:when (and (form-ctx? r) (not (gated? r)))) (row-head r)))
  (define by-head                         ; HEAD -> row, form contexts
    (for/hasheq ([r (table-rows t)]
                 #:when (and (gated? r) (form-ctx? r) (not (memq (row-head r) admitted-form-heads))))
      (values (row-head r) r)))
  (define by-ctx                          ; CTX -> ((HEAD . row) ...), clause/value contexts
    (for/fold ([h (hasheq)]) ([r (table-rows t)] #:when (and (gated? r) (not (form-ctx? r))))
      (hash-update h (row-ctx r) (lambda (l) (cons (cons (row-head r) r) l)) '())))
  (define found '())
  (define (hit! r) (unless (assq (row-id r) found) (set! found (cons (list (row-id r) (row-status r)) found))))
  (define (item-head x) (if (pair? x) (car x) x))
  (let walk ([x forms])
    (when (pair? x)
      (define h (car x))
      (when (symbol? h)
        (cond [(hash-ref by-head h #f) => hit!])
        (when (list? x)
          (for ([e (hash-ref by-ctx h '())])
            (when (memq (car e) (map item-head (cdr x))) (hit! (cdr e))))))
      (for-each walk (if (list? x) x (list (car x) (cdr x))))))
  (reverse found))

;; Canonical S-IR (G2S-DESIGN §2.3): flat n-ary nodes for the flat-nary heads, nested
;; single-binding let, and (ctor tag args ...) for constructor heads.
(define (sir-canonical t e)
  (define cs (table-canonical t))
  (define flat (cdr (assq 'flat-nary cs)))
  (define lets (cdr (assq 'nested-let cs)))
  (define ctor-tag (cadr (assq 'ctor-node cs)))
  (define ctors (map row-head (filter row-ctor? (table-rows t))))
  (let canon ([e e])
    (cond
      [(and (symbol? e) (memq e ctors)) (list ctor-tag e)]
      [(not (and (pair? e) (list? e))) e]
      [(memq (car e) flat)
       (define op (car e))
       (cons op (append-map (lambda (a)
                              (define c (canon a))
                              (if (and (pair? c) (eq? (car c) op)) (cdr c) (list c)))
                            (cdr e)))]
      [(and (memq (car e) lets) (>= (length (cdr e)) 5) (odd? (length (cdr e))))
       (define args (cdr e))
       (canon (list (car e) (car args) (cadr args) (cons (car e) (cddr args))))]
      [(memq (car e) lets) (cons (car e) (map canon (cdr e)))]
      [(memq (car e) ctors) (list* ctor-tag (car e) (map canon (cdr e)))]
      [(eq? (car e) ctor-tag) (list* ctor-tag (cadr e) (map canon (cddr e)))]
      [else (map canon e)])))

(module+ test
  (require rackunit)
  (define t (read-table))
  (check-equal? (table-problems t) '() "the shipped table is well formed")
  (check-true (cite-ok? "L§6"))
  (check-true (cite-ok? "L§8.4"))
  (check-true (cite-ok? "D§2.8"))
  (check-true (cite-ok? "A10"))
  (check-true (cite-ok? "R-g2s: G2S-DESIGN §1.5"))
  (check-true (cite-ok? "PROPOSED: D-OPEN 6"))
  (check-true (cite-ok? "PROPOSED: rev2-§O 2"))
  (for ([c '("" "L§" "A11" "A0" "G2S-DESIGN §1.4" "R-g2s: DSL-KERNEL K5" "PROPOSED: OPEN 6"
             "PROPOSED: D-OPEN six" "E5" "L§6 " "K6")])
    (check-false (cite-ok? c) c))
  ;; a bad citation, a status mismatch, an unknown erratum and a duplicate id are each red
  (define (with-row t id f)
    (struct-copy table t [rows (map (lambda (r) (if (eq? (row-id r) id) (f r) r)) (table-rows t))]))
  (define (red? t pat) (ormap (lambda (m) (regexp-match? pat m)) (table-problems t)))
  (check-true (red? (with-row t 'top:port (lambda (r) (struct-copy row r [cite "G2S-DESIGN §1.4"])))
                    #rx"BAD CITATION row top:port"))
  (check-true (red? (with-row t 'top:port (lambda (r) (struct-copy row r [cite "none"])))
                    #rx"BAD CITATION"))
  (check-true (red? (with-row t 'top:port (lambda (r) (struct-copy row r [status 'proposed])))
                    #rx"STATUS row top:port"))
  (check-true (red? (with-row t 'stmt:collect-errors (lambda (r) (struct-copy row r [status 'ratified])))
                    #rx"STATUS row stmt:collect-errors"))
  (check-true (red? (with-row t 'stmt:swallow (lambda (r) (struct-copy row r [erratum #f])))
                    #rx"STATUS row stmt:swallow"))
  (check-true (red? (with-row t 'stmt:swallow (lambda (r) (struct-copy row r [erratum 'E11])))
                    #rx"unknown erratum"))
  (check-true (red? (struct-copy table t [rows (cons (car (table-rows t)) (table-rows t))])
                    #rx"DUPLICATE row id"))
  (check-true (red? (with-row t 'top:port (lambda (r) (struct-copy row r [id 'top:ports])))
                    #rx"id must be top:port"))
  (check-true (red? (struct-copy table t [canonical (cons '(not-heads and) (table-canonical t))])
                    #rx"Shen macro head"))
  ;; per-operator availability (DV-1 data): defn may use K-IR operators only
  (for ([h '(add sub eq ne le gt lt ge and if or not let some-is k.fits?)])
    (check-true (defn-admissible? t h) (symbol->string h)))
  (for ([h '(div min2 max2 mul mul-small k.map-bounded k.fold-bounded cases cond error concat)])
    (check-false (defn-admissible? t h) (symbol->string h)))
  (check-equal? (table-banned t) '(mul mul-small div k.map-bounded k.fold-bounded cases cond error))
  ;; a banned head given K-IR availability is red, and stays inadmissible
  (define t-div (struct-copy table t [operators (map (lambda (o) (if (eq? (cadr o) 'div) '(op div (kir (prim "/")) (qir yes)) o))
                                                     (table-operators t))]))
  (check-true (red? t-div #rx"operator div is banned in defn"))
  (check-false (defn-admissible? t-div 'div))
  (check-true (red? (struct-copy table t [operators (cons '(op add (kir (prim "+")) (qir yes)) (table-operators t))])
                    #rx"operator add listed twice"))
  ;; CV-2: a PROPOSED construct outside a (draft) module
  (check-equal? (proposed-heads t) '(collect-errors holes))
  (define body '(op o (body (collect-errors v (check status (fail validation)) (then (respond 201 x))))))
  (check-equal? (draft-gate-violations t (list '(spec-module m (language g2s 1)) body)) '(collect-errors))
  (check-equal? (draft-gate-violations t (list '(spec-module m (language g2s 1) (draft)) body)) '())
  (check-equal? (draft-gate-violations
                 t (list '(spec-module m (language g2s 1))
                         '(op o (body (swallow (as wh) (catches throwable) (holes lh-x) (insert i t (values)))))))
                '(holes))
  (check-equal? (draft-gate-violations
                 t (list '(spec-module m (language g2s 1))
                         '(op o (body (swallow (as wh) (catches sql) (default n none) (insert i t (values)))))))
                '())
  ;; ST-1 (E-8): later and deferred constructs are found at any depth; admitted ones are not
  (check-false (red? (with-row t 'expr:json-extract (lambda (r) (struct-copy row r [status 'deferred]))) #rx"STATUS"))
  (check-equal? (row-status (row-by-id t 'expr:json-extract)) 'deferred)
  (check-equal? (row-status (row-by-id t 'json-extract:bad-json)) 'deferred)
  (define (q e) (list '(spec-module m (language g2s 1))
                      `(query q (body (select (where (from fc t) (= fc.p p)) (v ,e))) (cardinality zero-or-one))))
  (check-equal? (status-gate-violations t (q 'fc.config)) '())
  (check-equal? (status-gate-violations t (q '(json-extract fc.config (text 36))))
                '((expr:json-extract deferred)))
  (check-equal? (status-gate-violations t (q '(coalesce (json-extract fc.config (text 36) (bad-json none)) none)))
                '((expr:json-extract deferred) (json-extract:bad-json deferred)))
  (check-equal? (status-gate-violations t (list '(op o (body (when (json-contains c (text 120)) (respond 200 x))))))
                '((pred:json-contains later)))
  (check-equal? (status-gate-violations t (list '(query q (body (group r (group-concat a) (group-concat b))))))
                '((rel:group-concat later)))
  (check-equal? (status-gate-violations t (list '(port p (dry-run simulate))))
                '((dry-run:simulate later)))
  (check-equal? (status-gate-violations t (list '(port p (dry-run suppress)) '(op o (body (simulate x))))) '())
  ;; a head shared with an admitted form row is not gated by its form-context use
  (define t-shared (struct-copy table t [rows (cons (row 'expr:json-contains 'json-contains 'expr "K7" "L§8.1" 'ratified #f '() #f)
                                                    (table-rows t))]))
  (check-equal? (status-gate-violations t-shared (list '(op o (body (json-contains c x))))) '())
  ;; canonical S-IR: nesting differences print the same (RD-7 shape), let nests, ctors are nodes
  (check-equal? (sir-canonical t '(and a (and b c))) '(and a b c))
  (check-equal? (sir-canonical t '(and (and a b) c)) '(and a b c))
  (check-equal? (sir-canonical t '(or a (and b (and c d)) (or e f))) '(or a (and b c d) e f))
  (check-equal? (sir-canonical t '(let x 1 y 2 (add x y))) '(let x 1 (let y 2 (add x y))))
  (check-equal? (sir-canonical t '(some (add n 1))) '(ctor some (add n 1)))
  (check-equal? (sir-canonical t 'none) '(ctor none))
  (check-equal? (sir-canonical t '(ctor some (and a (and b c)))) '(ctor some (and a b c))))
