#lang racket/base
;; l2-diff: the L2 and DX harness (G2S-06′a, G2S-06′b; G2-DAG-PG rows G2S-06′a/b; INTEGRATION §6.2 L2;
;; G2S-DESIGN §2.5 DX). tcb-report class: untrusted. It only translates, runs q-interp and writes
;; files; g2s-kx.rkt --suite l2 / dx compares, and the mutants SM-3, SM-4, SM-5, SM-K1, QM-00 (L2) and DX-1
;; check that the comparison can fail in both directions.
;;
;;   racket compiler/lang/l2-diff.rkt prep OUTDIR
;;     For each corpus below, writes OUTDIR/<c>.g2s.shen (the DSL module: one `query` per Q-IR query,
;;     one `op` per transaction; for corpus c7, specs/c7-shaped.g2s.shen itself, with hand-written
;;     Q-IR twins of its queries in lang/shen/kx/l2/c7-queries.json), OUTDIR/<c>.data.shen (Shen code setting sir-eval's l2.* globals: the
;;     schema, the codec keys' pad attributes, the seeded database and the cases) and
;;     OUTDIR/<c>.expected (q-interp under Q-conc, in sir-eval's line format: "<case> <fact>").
;;     Prints "L2-CORPUS <c> cases=N" and one "L2-SKIP <c> <case> <reason>" per case that has no DSL
;;     spelling (the suite pins that set exactly).
;;   racket compiler/lang/l2-diff.rkt dx OUTDIR
;;     For each DX module (specs/c7-shaped.g2s.shen; the KX prelude with its defn cases), writes
;;     OUTDIR/dx-<m>.g2s.shen (a copy) and OUTDIR/dx-<m>.data.shen (dx.cases: every defn applied to
;;     the boundary values of its argument types, int ranges from the module's type forms, so
;;     2^31-1 for a 32-bit signed type; options as none and some of each). Prints "DX-CORPUS <m> defns=N calls=M".
;;
;; The DSL text is a translation of each Q-IR twin, mechanical and untrusted: Q-IR names resolve as
;; q-interp resolves them (join-output-cols' r_ renaming, l./r. qualifiers), each scan becomes
;; (from T aK) and each column reference aK.C. A translation error turns into a mismatch, never into
;; agreement, unless sir-eval and q-interp err the same way on the same tuple (the common mode of
;; this corpus, recorded in wf3/G2S-06pa/RECORD.md). Text cells carry their codec keys: per
;; collation of the corpus, q-coll's key_c of the value cut into its per-character units (DECIDE
;; OPEN 9, G2-30b; precomputed here with q-coll's coll-key, never looked up in Shen).
(require racket/list racket/string racket/match racket/file racket/port racket/runtime-path json file/sha1
         "../q-schema.rkt"
         (only-in "../q-interp.rkt" krow-tuple dcol dtable dtable-name dtable-cols dcol-type dcol-name
                  dcol-nullable? dcol-charset dtable-primary dtable-uniques dtable-fks dtable-defaults
                  q-dml q-tx-locks q-identity-sync)
         (only-in "../q-dom.rkt" Q-conc run-q-conc)
         (only-in "../q-coll.rkt" coll-named coll-width coll-key coll-pad?)
         "../q-import.rkt"
         "dsl-read.rkt")
(provide translate-rel
         ;; G2S-07: compiler/lang/l3-loop.rkt reuses the DML schema reader and the Shen value printers
         dml-schema text-val shen-int sl sl* show-text)

(define-runtime-path here-dir ".")
(define root (simplify-path (build-path here-dir 'up 'up)))
(define (R . ps) (apply build-path root ps))

(struct skip (reason))
(define (skip! fmt . a) (raise (skip (apply format fmt a))))

;; ---------------------------------------------------------------- Shen text
(define lint-bound (- (expt 2 61) 1))
(define (shen-int n) (if (<= (- lint-bound) n lint-bound) (number->string n) (format "(k.i64-of-string ~s)" (number->string n))))
(define (cps s) (for/list ([c (in-string s)]) (char->integer c)))
(define (sym s) (if (symbol? s) (symbol->string s) s))
;; a Shen list literal of already-printed items
(define (sl . items) (string-append "[" (string-join items " ") "]"))
(define (sl* items) (apply sl items))

;; codec keys (G2-30b, DECIDE OPEN 9): per collation, q-coll's key_c of the value (coll-key: the
;; weights of rtrim_sp(x) under PAD, of x under NO PAD), cut into its fixed-width units, one integer
;; per character. A value outside a collation's domain gets no key under it.
(define (weights coll s)
  (with-handlers ([exn:fail? (lambda (e) #f)])
    (define w (coll-width (coll-named coll)))
    (define k (coll-key coll s))
    (for/list ([i (in-range 0 (bytes-length k) w)])
      (for/fold ([n 0]) ([b (in-bytes k i (+ i w))]) (+ (* n 256) b)))))
(define (text-val s colls)
  (sl "t" (sl* (map number->string (cps s)))
      (sl* (for*/list ([c colls] [w (in-value (weights c s))] #:when w)
             (sl* (cons (sym c) (map number->string w)))))))
;; a query-corpus cell: int, NULL, bool, text (enum labels are text)
(define (qval v colls)
  (cond [(eq? v 'null) "null"]
        [(eq? v #t) "true"] [(eq? v #f) "false"]
        [(exact-integer? v) (shen-int v)]
        [(string? v) (text-val v colls)]
        [else (error 'l2-diff "unsupported cell ~s" v)]))

;; ---------------------------------------------------------------- line format (sir-eval's q.show)
(define (show-text s) (string-append "t:" (string-join (map number->string (cps s)) ".")))
(define (show-q v)
  (cond [(eq? v 'null) "NULL"] [(eq? v #t) "true"] [(eq? v #f) "false"]
        [(exact-integer? v) (number->string v)]
        [(string? v) (show-text v)]
        [else (error 'l2-diff "unsupported value ~s" v)]))
(define (show-d col v)
  (cond [(eq? v 'null) "NULL"]
        [(and (pair? v) (eq? (car v) 'db-clock)) (format "@clock~a" (cadr v))]
        [else (match (dcol-type col)
                [(list 'decimal _ s _) (format "d:~a/~a" (* v (expt 10 s)) s)]
                [_ (cond [(exact-integer? v) (number->string v)]
                         [(string? v) (show-text v)]
                         [else (error 'l2-diff "unsupported stored value ~s" v)])])]))

;; ---------------------------------------------------------------- Q-IR -> DSL relation
;; env: list of (name . dsl-symbol) in column order; returns (values dsl env)
(define (op x) (if (string? x) (string->symbol x) x))
(define (fresh-right-name base used)
  (if (not (member base used)) base
      (let loop ([k 1])
        (define cand (if (= k 1) (format "r_~a" base) (format "r~a_~a" k base)))
        (if (member cand used) (loop (add1 k)) cand))))
(define (translate-rel q schema #:top [top? #t] #:counter [ctr (box 0)] #:cursor [cursor-box (box #f)])
  (define (alias!) (set-box! ctr (add1 (unbox ctr))) (format "a~a" (unbox ctr)))
  (define (go n top?)
    (match n
      [(list (app op 'scan) t)
       (define a (alias!))
       (values `(from ,(string->symbol t) ,(string->symbol a))
               (for/list ([c (q-table-cols (schema-table schema t))])
                 (cons (q-col-name c) (string->symbol (format "~a.~a" a (q-col-name c))))))]
      [(list (app op 'filter) p r)
       (define-values (d env) (go r #f))
       (values `(where ,d ,(pred p (single env))) env)]
      [(list (app op (and k (or 'join 'left-join))) l r on)
       (define-values (dl el) (go l #f))
       ;; the DSL's left-join takes a single table on its right: right-side filters move into ON, which
       ;; is the same relation (a right row whose filter is not T matches nothing either way)
       (define-values (rbase rfilters)
         (if (eq? k 'left-join)
             (let loop ([x r] [ps '()])
               (match x [(list (app op 'filter) p y) (loop y (cons p ps))] [_ (values x ps)]))
             (values r '())))
       (define-values (dr er) (go rbase #f))
       (when (and (eq? k 'left-join) (not (eq? (car dr) 'from)))
         (skip! "a left-join whose right side is not a single table has no DSL spelling (K8)"))
       (define env (let loop ([rs er] [used (map car el)] [acc '()])
                     (if (null? rs) (append el (reverse acc))
                         (let ([nm (fresh-right-name (car (car rs)) used)])
                           (loop (cdr rs) (cons nm used) (cons (cons nm (cdr (car rs))) acc))))))
       (define on* (pred on (two el er)))
       (values `(,k ,dl ,dr ,(if (null? rfilters) on* `(and ,on* ,@(for/list ([p rfilters]) (pred p (single er))))))
               env)]
      [(list (app op 'project) items r)
       (unless top? (skip! "a projection below the top has no DSL spelling (select is outermost)"))
       (define-values (d env) (go r #f))
       (values `(select ,d ,@(for/list ([it items])
                               (match it
                                 [(list (app op 'as) src dst) (list (string->symbol dst) (lookup env src))]
                                 [(? string? c) (list (string->symbol c) (lookup env c))])))
               (for/list ([it items]) (match it [(list _ _ dst) (cons dst #f)] [c (cons c #f)])))]
      [(list (app op 'distinct) r)
       (unless top? (skip! "a distinct below the top has no DSL spelling"))
       (define-values (d env) (go r #t))
       (values `(distinct ,d) env)]
      ;; G2S-06′b: (group KEYS DEPS AGGS rel) -> (group R (keys K ...) (aggs (F AGG) ...)). The DSL
      ;; group has no deps clause: a dependent column is written as a further key, the same groups
      ;; because q-rules fd-group admits only columns the keys determine (a dep's shown value is the
      ;; row's own, and a key's the class representative: equal under the FD for every corpus case,
      ;; which L2 checks). After the group, a key or dep is named by its DSL column symbol and an
      ;; aggregate by its name, so a filter above (HAVING) reads them.
      [(list (app op 'group) keys deps aggs r)
       (define-values (d env) (go r #f))
       (define ks (for/list ([c (append keys deps)]) (lookup env c)))
       (values `(group ,d (keys ,@ks) (aggs ,@(for/list ([a aggs])
                                               (match a
                                                 [(list nm (list (app op (and f (or 'max 'min 'sum 'count-col))) c))
                                                  (list (string->symbol nm) (list f (lookup env c)))]
                                                 [(list nm (list (app op 'count)))
                                                  (list (string->symbol nm) (list 'count))]
                                                 [_ (skip! "an aggregate with no DSL spelling ~s" a)]))))
               (append (for/list ([c (append keys deps)] [k ks]) (cons c k))
                       (for/list ([a aggs]) (cons (car a) (string->symbol (car a))))))]
      ;; (group-sum KEYS COL ALIAS rel) is (group KEYS () ((ALIAS (sum COL))) rel)
      [(list (app op 'group-sum) keys c alias r)
       (go (list "group" keys '() (list (list alias (list "sum" c))) r) top?)]
      [(list (app op 'union-all) _ _) (skip! "union-all has no DSL spelling (no rel:union row)")]
      [(list (app op 'fixpoint) _ _ _) (skip! "fixpoint has no DSL spelling (the DSL has no recursive relation)")]
      ;; G2S-06′b: order, limit and keyset, at the top only (q-rules order-top). The DSL's keys are
      ;; ascending only (no direction row, G2S-LANGUAGE §7.4 NG-3): a desc key has no spelling.
      ;; (order-by KEYS rel) -> (order R K ...); (limit N (order-by KEYS rel)) -> the first page of a
      ;; keyset with no cursor and no probe, (keyset R (order K ...) (cursor (none)) (limit N) (probe 0));
      ;; (keyset KEYS (after|before P ...) N PROBE rel) -> (keyset R (order K ...) (cursor kcur) (limit N)
      ;; (probe PROBE)), kcur the query's one cursor parameter (the decoded cursor: its direction and
      ;; one value per key, cursor-params below).
      [(list (app op 'order-by) keys r)
       (unless top? (skip! "an order below the top"))
       (no-desc keys)
       (define-values (d env) (go r #f))
       (values `(order ,d ,@(order-keys keys env)) env)]
      [(list (app op 'limit) n (list (app op 'order-by) keys r))
       (unless top? (skip! "a limit below the top"))
       (no-desc keys)
       (define-values (d env) (go r #f))
       (values `(keyset ,d (order ,@(order-keys keys env)) (cursor (none)) (limit ,(pred n #f)) (probe 0)) env)]
      [(list (app op 'keyset) keys (list (app op (and side (or 'after 'before))) ps ...) n probe r)
       (unless top? (skip! "a keyset below the top"))
       (no-desc keys)
       (define-values (d env) (go r #f))
       (define ks (order-keys keys env))
       (set-box! cursor-box (cons side (for/list ([p ps]) (match p [(list (app op 'param) nm _) (sym nm)]))))
       (values `(keyset ,d (order ,@ks) (cursor kcur) (limit ,(pred n #f)) (probe ,probe)) env)]
      [_ (skip! "no DSL spelling for ~s" n)]))
  (define (no-desc keys)
    (for ([k keys] #:when (match k [(list _ (app op 'desc) _ ...) #t] [_ #f]))
      (skip! "a desc order key has no spelling (no direction row, G2S-LANGUAGE §7.4 NG-3)")))
  (define (order-keys keys env)
    (for/list ([k keys])
      (match k
        [(list c (app op 'asc)) (lookup env c)]
        [(list c (app op 'asc) (app op 'nulls_low)) `(nulls-low ,(lookup env c))]
        [(list c (app op 'asc) (app op 'nulls_high)) `(nulls-high ,(lookup env c))]
        [_ (skip! "an order key ~s" k)])))
  (define (lookup env c)
    (define hit (assoc c env))
    (unless (and hit (cdr hit)) (skip! "column ~a after a select" c))
    (cdr hit))
  ;; resolvers: a column reference -> its DSL symbol
  (define ((single env) ref)
    (match ref
      [(list (app op 'col) (? string? c)) (lookup env c)]
      [(? string? c) (lookup env c)]))
  (define ((two el er) ref)
    (define (side s) (case (op s) [(l lhs) el] [(r rhs) er] [else (skip! "join side ~s" s)]))
    (match ref
      [(list (app op 'col) s (? string? c)) (lookup (side s) c)]
      [(? string? s)
       (match (regexp-match #px"^(l|lhs|r|rhs)\\.([a-z][a-z0-9_]*)$" s)
         [(list _ sd c) (lookup (side sd) c)]
         [#f (define li (assoc s el)) (define ri (assoc s er))
             (cond [(and li ri) (skip! "ambiguous join column ~a" s)]
                   [li (lookup el s)] [ri (lookup er s)]
                   [else (skip! "unknown join column ~a" s)])])]))
  (define (pred p res)
    (define (e x) (pred x res))
    (match p
      [#t 'true] [#f 'false] ['null '(none)]
      [(? exact-integer? n) n]
      [(list (app op 'param) nm _) (string->symbol (sym nm))]
      [(list (app op 'collate) a c) `(collate ,(e a) ,(string->symbol c))]
      [(list (app op 'not) a) `(not ,(e a))]
      [(list (app op (and o (or 'and 'or))) a b) `(,o ,(e a) ,(e b))]
      [(list (app op (and o (or 'is-null 'not-null))) a) `(,o ,(e a))]
      [(list (app op 'in) a (? list? ms)) `(in ,(e a) ,@(map e ms))]
      [(list (app op '!=) a b) `(<> ,(e a) ,(e b))]
      [(list (app op (and o (or '= '< '<= '> '>= 'contains))) a b) `(,o ,(e a) ,(e b))]
      [(list (app op (or 'row< 'row>)) _ _) (skip! "row comparison is G2S-06′b (keyset)")]
      [(or (? string?) (list (app op 'col) _ ...)) (res p)]
      [_ (skip! "no DSL spelling for the predicate ~s" p)]))
  (go q top?))

;; ---------------------------------------------------------------- printing DSL
(define (dsl x)
  (cond [(pair? x) (string-append "(" (string-join (map dsl x) " ") ")")]
        [(null? x) "()"]
        [(string? x)
         (when (regexp-match? #rx"[\"\\\\]|c#" x) (skip! "a text literal the DSL reader would escape"))
         (format "\"~a\"" x)]
        [else (format "~a" x)]))

;; ---------------------------------------------------------------- query corpora
(define (query-corpus id schema-path queries-path seed cases #:module [module-path #f])
  (define schema (load-q-schema schema-path))
  (define entries (hash-ref (call-with-input-file queries-path read-json) 'queries))
  (define colls
    (remove-duplicates
     (append (for*/list ([t (q-schema-tables schema)] [c (q-table-cols t)] #:when (type-collation (q-col-type c)))
               (type-collation (q-col-type c)))
             (let walk ([x entries])
               (match x
                 [(list "collate" a (? string? c)) (cons (string->symbol c) (walk a))]
                 [(? list?) (append-map walk x)]
                 [(? hash?) (append-map walk (hash-values x))]
                 [_ '()])))))
  (define skips '())
  ;; #:module: the DSL module is given (written by hand, e.g. specs/c7-shaped.g2s.shen) and the Q-IR
  ;; entries are its twins, so nothing is translated; its tables come from the module (l2.schema [])
  ;; forms: (name dsl-text cursor), cursor #f or (side param ...): a keyset's cursor parameters,
  ;; which the DSL query takes as its one parameter kcur (a declared cursor type, (option T)); a
  ;; case binds kcur to the decoded cursor [cursor after|before V ...] (G2S-06′b, l2.* data below)
  (define forms
    (for*/list ([e (if module-path '() entries)]
                [d (in-value
                    (with-handlers ([skip? (lambda (s) (set! skips (cons (cons (hash-ref e 'name) (skip-reason s)) skips)) #f)])
                      (unless (equal? (hash-ref e 'kind "rel") "rel") (skip! "a datalog query (recursive rules) has no DSL spelling"))
                      (define cb (box #f))
                      (define-values (d _env) (translate-rel (hash-ref e 'spec) schema #:cursor cb))
                      (define name (hash-ref e 'name))
                      (define cur (unbox cb))
                      (define ctype (string->symbol (format "~a-cursor" name)))
                      (define ps (for/list ([p (hash-ref e 'params '())])
                                   (if (hash? p)
                                       (list (string->symbol (hash-ref p 'name)) (string->symbol (hash-ref p 'type)))
                                       (list (string->symbol (car p)) (string->symbol (cadr p))))))
                      (list
                       (string-append
                        (if cur
                            (string-append
                             (dsl `(type ,ctype (cursor ,(string->symbol name)
                                                        (keys ,@(for/list ([p (cdr cur)])
                                                                  (or (assq (string->symbol p) ps) (skip! "cursor parameter ~a" p))))
                                                        (scope int))))
                             "\n")
                            "")
                        (dsl `(query ,(string->symbol name)
                                     (params ,@(for/list ([p ps] #:unless (and cur (member (symbol->string (car p)) (cdr cur)))) p)
                                             ,@(if cur (list `(kcur (option ,ctype))) '()))
                                     (body ,d))))
                       cur)))]
                #:when d)
      (cons (hash-ref e 'name) d)))
  (define cursors (for/hash ([f forms]) (values (car f) (caddr f))))
  (define ast (for/hash ([e entries]) (values (hash-ref e 'name) (hash-ref e 'spec #f))))
  (define live (for/list ([c cases] #:when (or module-path (assoc (car c) forms))) c))
  ;; G2S-06′b: the order-sensitive queries (order-by, limit and keyset at the top) print each row with
  ;; its position, so the comparison (which sorts lines) sees the order
  (define (ordered? n) (and (not module-path) (match (hash-ref ast n #f) [(list* (app op (or 'order-by 'limit 'keyset)) _) #t] [_ #f])))
  (define (type-shen t)
    (cond [(type-collation t) (sl "text" (sym (type-collation t)))]
          [(memq t '(int bool)) (sym t)]
          [(type-enum-labels t) (sl* (cons "enum" (for/list ([l (type-enum-labels t)]) (sl* (map number->string (cps l))))))]
          [else "text"]))
  ;; per collation: its pad unit (the weight of U+0020, the first unit of key_c(" x")) under PAD,
  ;; none under NO PAD; sir-eval's collated order is q-coll's pad-compare over the trimmed keys
  (define (pad-of c)
    (if (coll-pad? (coll-named c)) (number->string (car (weights c " x"))) "none"))
  (define (binds c)
    (define cur (hash-ref cursors (car c) #f))
    (define ps (cadr c))
    (define (val p) (qval (caddr p) colls))
    (if cur
        (append (for/list ([p ps] #:unless (member (sym (car p)) (cdr cur))) (sl (sym (car p)) (val p)))
                (list (sl "kcur" (sl* (list* "cursor" (sym (car cur))
                                             (for/list ([n (cdr cur)]) (val (or (findf (lambda (p) (equal? (sym (car p)) n)) ps)
                                                                                (error 'l2-diff "~a: no cursor value ~a" (car c) n)))))))))
        (for/list ([p ps]) (sl (sym (car p)) (val p)))))
  (define data
    (list
     (format "(set l2.pads ~a)" (sl* (for/list ([c colls]) (format "[~a | ~a]" (sym c) (pad-of c)))))
     (format "(set l2.schema ~a)"
             (if module-path "[]"
             (sl* (for/list ([t (q-schema-tables schema)])
                    (sl* (cons (q-table-name t) (for/list ([c (q-table-cols t)]) (sl (q-col-name c) (type-shen (q-col-type c))))))))))
     (format "(set l2.db ~a)"
             (sl* (for/list ([t (q-schema-tables schema)])
                    (sl* (cons (q-table-name t) (for/list ([r (hash-ref seed (q-table-name t) '())]) (sl* (for/list ([v r]) (qval v colls)))))))))
     (format "(set l2.cases ~a)"
             (sl* (for/list ([c live])
                    (sl "q" (car c) (sl* (binds c))))))))
  (define expected
    (append*
     (for/list ([c live] [i (in-naturals)])
       (define ord? (ordered? (car c)))
       (define rows
         (with-handlers ([exn:fail? (lambda (e) (list (format "ERROR q-interp: ~a" (exn-message e))))])
           (for/list ([tup (run-q-conc (hash-ref ast (car c)) seed schema (for/hash ([p (cadr c)]) (values (car p) (caddr p))))]
                      [k (in-naturals)])
             (string-append (if ord? (format "ORD ~a " k) "ROW ") (string-join (map show-q tup) "|")))))
       (for/list ([l (append rows '("END"))]) (format "~a ~a" i l)))))
  (values (if module-path (file->string module-path)
              (string-append "(spec-module l2-" id " (language g2s 1))\n" (string-join (map cadr forms) "\n") "\n"))
          (string-join data "\n")
          expected
          (for/list ([s (reverse skips)]) (format "~a ~a" (car s) (cdr s)))
          (map car live)))

;; ---------------------------------------------------------------- DML corpora
(define (hex bs) (string-append* (for/list ([b bs]) (string-append (if (< b 16) "0" "") (number->string b 16)))))
(define (json->default x)
  (match x ["identity" 'identity] ["db-clock" 'db-clock] [(hash-table ('lit (? string? v))) (list 'lit v)]))
;; as checks/qstrict.rkt's strict-schema: q-import's typed columns, keys from the corpus
(define (dml-schema schema-path keys)
  (define bs (call-with-input-file schema-path port->bytes))
  (define tables (import-schema-bytes bs (hex (sha256-bytes bs)) "tenant" #f))
  (define sj (with-input-from-bytes bs read-json))
  (define (raw-type t c)
    (hash-ref (findf (lambda (x) (equal? (hash-ref x 'name) c)) (hash-ref (hash-ref (hash-ref sj 'tables) (string->symbol t)) 'columns)) 'type))
  (for/list ([tb tables])
    (define t (imp-table-name tb))
    (define k (hash-ref keys (string->symbol t)))
    (dtable t
            (for/list ([c (imp-table-cols tb)])
              (dcol (imp-col-name c)
                    (if (regexp-match? #px"^\\s*tinyint\\(1\\)" (string-downcase (raw-type t (imp-col-name c)))) '(bool) (imp-col-type c))
                    (imp-col-nullable? c) (imp-col-charset c)))
            (hash-ref k 'primary)
            (for/list ([u (hash-ref k 'unique)]) (cons (car u) (cadr u)))
            (hash-ref k 'fks)
            (sort (for/list ([(c d) (hash-ref k 'defaults (hash))]) (cons (symbol->string c) (json->default d))) string<? #:key car))))

(define (dtype-shen t)
  (match t
    [(list 'int b u) (sl "int" (number->string b) (if u "true" "false"))]
    [(list 'decimal p s u) (sl "decimal" (number->string p) (number->string s) (if u "true" "false"))]
    [(list 'text kind n) (sl "text" kind (if n (number->string n) "0"))]
    [(list 'date) (sl "date")]
    [(list (and k (or 'datetime 'timestamp)) f) (sl (sym k) (number->string f))]
    [(list 'bool) (sl "bool")]
    [_ (sl "other")]))
(define (dval col v)
  (cond [(eq? v 'null) "null"]
        [(and (rational? v) (match (dcol-type col) [(list 'decimal _ s _) s] [_ #f]))
         => (lambda (s) (sl "dec" (shen-int (* v (expt 10 s))) (number->string s)))]
        [(exact-integer? v) (shen-int v)]
        [(string? v) (text-val v '())]
        [else (error 'l2-diff "unsupported seed value ~s" v)]))
(define (schema-data schema)
  (format "(set l2.dschema ~a)"
          (sl* (for/list ([tb schema])
                 (sl (dtable-name tb)
                     (sl* (for/list ([c (dtable-cols tb)])
                            (sl (dcol-name c) (dtype-shen (dcol-type c)) (if (dcol-nullable? c) "true" "false")
                                (or (dcol-charset c) "none"))))
                     (sl* (dtable-primary tb))
                     (sl* (for/list ([u (dtable-uniques tb)]) (sl* (cons (car u) (cdr u)))))
                     (sl* (for/list ([f (dtable-fks tb)]) (sl (car f) (sl* (cadr f)) (caddr f) (sl* (cadddr f)))))
                     (sl* (for/list ([d (dtable-defaults tb)])
                            (sl (car d) (match (cdr d) ['identity "identity"] ['db-clock "db-clock"]
                                          [(list 'lit v) (sl "lit" (text-val v '()))])))))))))
(define (db-data schema db)
  (format "(set l2.db0 ~a)"
          (sl (sl* (for/list ([tb schema])
                     (sl* (cons (dtable-name tb)
                                (for/list ([r (hash-ref db (dtable-name tb) '())])
                                  (sl* (for/list ([c (dtable-cols tb)] [v r]) (dval c v))))))))
              (sl* (for/list ([tb schema] #:when (hash-has-key? db (cons 'identity (dtable-name tb))))
                     (format "[~a | ~a]" (dtable-name tb) (shen-int (hash-ref db (cons 'identity (dtable-name tb))))))))))

;; a statement step -> DSL statement(s); names numbered per op
(define (dml-stmt st k sps)
  (define nm (format "s~a" k))
  (define (val v)
    (match v ['null '(none)] [(? exact-integer? n) n] [(? string? s) s]
      [_ (skip! "a DML value ~s" v)]))
  (define (expr e)
    (match e
      ['null '(none)] [(? exact-integer? n) n]
      [(list (app op 'lit) (? string? s)) s]
      [(list (app op 'db-clock)) (skip! "(db-clock) has no DSL spelling (the clock is a port, G3 from-instant)")]
      [(list (app op (and o (or 'add 'sub))) a b) `(,o ,(expr a) ,(expr b))]
      [(? string? c) `(col ,(string->symbol c))]
      [_ (skip! "a DML expression ~s" e)]))
  (define (wpred p)
    (match p
      [#t 'true] [#f 'false] ['null '(none)] [(? exact-integer? n) n]
      [(? string? c) `(col ,(string->symbol c))]
      [(list (app op 'col) (? string? c)) `(col ,(string->symbol c))]
      [(list (app op 'not) a) `(not ,(wpred a))]
      [(list (app op (and o (or 'and 'or))) a b) `(,o ,(wpred a) ,(wpred b))]
      [(list (app op (and o (or 'is-null 'not-null))) a) `(,o ,(wpred a))]
      [(list (app op 'in) a (? list? ms)) `(in ,(wpred a) ,@(map wpred ms))]
      [(list (app op '!=) a b) `(<> ,(wpred a) ,(wpred b))]
      [(list (app op (and o (or '= '< '<= '> '>=))) a b) `(,o ,(wpred a) ,(wpred b))]
      [_ (skip! "a WHERE predicate ~s" p)]))
  (define (pairs ps) (for/list ([p ps]) (list (string->symbol (car p)) (expr (cadr p)))))
  (define (stmt s)
    (match s
      [(list (app op 'insert) t cs (list vs))
       `(insert ,(string->symbol nm) ,(string->symbol t) (values ,@(for/list ([c cs] [v vs]) (list (string->symbol c) (val v)))))]
      [(list (app op 'insert) _ _ _) (skip! "a multi-row insert has no DSL spelling (one (values ...) row, K8)")]
      [(list* (app op (and kind (or 'update 'update-dirty))) t (list (app op 'where) p) (list* (app op 'assign) as) more)
       `(,(if (eq? kind 'update) 'update-present 'update-dirty) ,(string->symbol nm) ,(string->symbol t) (where ,(wpred p))
         (assign ,@(pairs as))
         ,@(match more ['() '()] [(list (list* (app op 'touch) ts)) (list `(touch ,@(pairs ts)))]))]
      [_ (skip! "a DML statement ~s" s)]))
  (match st
    [(list "fail" s) (values (append (stmt s) (list `(on (sql-err e) (fail db-rejected)))) sps)]
    [(list "continue" s) (values `(swallow (as ,(string->symbol (format "w~a" k))) (catches sql) ,(stmt s)) sps)]
    [(list "lock" n p) (values `(lock ,(string->symbol (format "l~a" k)) ,(string->symbol n) ,p) sps)]
    [(list "savepoint") (define sp (string->symbol (format "sp~a" k))) (values `(savepoint ,sp) (cons sp sps))]
    [(list (and e (or "release" "rollback-to")))
     (when (null? sps) (skip! "~a without a savepoint" e))
     (values (list (string->symbol e) (car sps)) (cdr sps))]
    [_ (skip! "a transaction step ~s" st)]))

(define (dml-corpus id schema-path corpus-path #:suite suite)
  (define cj (call-with-input-file corpus-path read-json))
  (define schema (dml-schema schema-path (hash-ref cj 'keys)))
  (define seed-db
    (for/fold ([db (hash)]) ([s (hash-ref cj 'seed)])
      (define-values (r db2) (q-dml Q-conc schema db s))
      (unless (eq? (car r) 'ok) (error 'l2-diff "~a: seed statement ~s gives ~s" id s r))
      db2))
  (define db0 (if (eq? suite 'tx) (q-identity-sync schema seed-db) seed-db))
  (define tpls (hash-ref cj 'templates '()))
  (define skips '())
  (define live '())                         ; (name ops-dsl progs elsewhere)
  (for ([c (hash-ref cj 'cases)])
    (define name (hash-ref c 'name))
    (with-handlers ([skip? (lambda (s) (set! skips (cons (cons name (skip-reason s)) skips)))])
      (when (hash-has-key? c 'sessions) (skip! "a two-session case (raw SQL and engine observations) has no DSL spelling"))
      (define txs (if (hash-has-key? c 'txs) (hash-ref c 'txs) (list (hash-ref c 'tx))))
      (define ops
        (for/list ([tx txs] [j (in-naturals 1)])
          (define-values (ss _sps)
            (for/fold ([acc '()] [sps '()] #:result (values (reverse acc) sps)) ([st tx] [k (in-naturals 1)])
              (define-values (d sps2) (dml-stmt st k sps))
              (values (cons d acc) sps2)))
          (dsl `(op ,(string->symbol (format "~a-t~a" name j)) (body (tx ,@ss))))))
      (set! live (cons (list name ops txs (hash-ref c 'elsewhere '())) live))))
  (set! live (reverse live))
  (define (prog tx) (for/list ([st tx]) (match st [(list m s) (list (string->symbol m) s)] [(list* h r) (cons (string->symbol h) r)])))
  (define (held-line i h)
    (format "HELD ~a ~a" i (string-join (sort (for/list ([(k n) (in-hash h)]) (format "~a:~a=~a" (car k) (cdr k) n)) string<?) ",")))
  (define (step-line i t)
    (match t
      [(list 'ok a l) (format "STEP ~a ok ~a ~a" i a (if (eq? l 'null) "NULL" l))]
      [(cons 'err s) (format "STEP ~a err ~a" i (string-join (map symbol->string s) ","))]
      [(list 'lock g) (format "STEP ~a lock ~a" i g)]
      ['ok (format "STEP ~a sp" i)]))
  (define expected
    (append*
     (for/list ([c live] [ci (in-naturals)])
       (define busy (caddr (cdr c)))
       (define lines
         (with-handlers ([exn:fail? (lambda (e) (list (format "ERROR q-interp: ~a" (exn-message e))))])
           (for/fold ([db db0] [first 1] [acc '()] #:result
                      (append acc
                              (for*/list ([tb schema] [r (hash-ref db (dtable-name tb) '())])
                                (format "TABLE ~a ~a" (dtable-name tb) (string-join (for/list ([col (dtable-cols tb)] [v r]) (show-d col v)) "|")))
                              (for/list ([tb schema] #:when (hash-has-key? db (cons 'identity (dtable-name tb))))
                                (format "COUNTER ~a ~a" (dtable-name tb) (hash-ref db (cons 'identity (dtable-name tb)))))
                              '("END")))
                     ([tx (caddr c)] [j (in-naturals 1)])
             (define p (prog tx))
             (define-values (trace outcome post hs) (q-tx-locks Q-conc schema db p #:templates tpls #:elsewhere busy #:first first))
             (values post (+ first (length p))
                     (append acc
                             (for/list ([l (append (append* (for/list ([t trace] [h hs] [i (in-naturals first)]) (list (step-line i t) (held-line i h))))
                                                   (list (match outcome ['commit "OUTCOME commit"] [(list 'rollback i) (format "OUTCOME rollback ~a" i)])))])
                               (format "T~a ~a" j l)))))))
       (for/list ([l lines]) (format "~a ~a" ci l)))))
  (define data
    (list (schema-data schema)
          (db-data schema db0)
          (format "(set l2.templates ~a)" (sl* (for/list ([t tpls]) (sl* (map (lambda (x) (if (string? x) x (shen-int x))) t)))))
          (format "(set l2.cases ~a)"
                  (sl* (for/list ([c live])
                         (sl "tx" (car c) (sl* (for/list ([j (in-range 1 (add1 (length (caddr c))))]) (format "~a-t~a" (car c) j)))
                             (sl* (for/list ([b (caddr (cdr c))]) (sl (car b) (shen-int (cadr b)))))))))))
  (values (string-append "(spec-module l2-" id " (language g2s 1))\n" (string-join (append* (map cadr live)) "\n") "\n")
          (string-join data "\n")
          expected
          (for/list ([s (reverse skips)]) (format "~a ~a" (car s) (cdr s)))
          (map car live)))

;; ---------------------------------------------------------------- the corpora
;; checks/q-oracle.rkt's built-in seed and cases, read as data (its module is not loaded: it requires
;; the whole q-compiler)
(define (q-oracle-literal name)
  (define forms (with-input-from-file (R "checks" "q-oracle.rkt") (lambda () (read-line) (port->list read))))
  (define rhs (for/first ([f forms] #:when (and (pair? f) (eq? (car f) 'define) (eq? (cadr f) name))) (caddr f)))
  (eval rhs (make-base-namespace)))
(define (corpus-json p k) (hash-ref (call-with-input-file p read-json) k))
(define (seed-of j) (for/hash ([(k v) (in-hash j)]) (values (symbol->string k) v)))
(define (cases-of j) (for/list ([c j]) (list (car c) (cadr c))))

(define corpora
  (list
   (list "qoracle" (lambda () (query-corpus "qoracle" (R "specs" "q-schema.json") (R "specs" "queries.json")
                                            (q-oracle-literal 'seed-db) (q-oracle-literal 'test-cases))))
   (list "qnull" (lambda () (query-corpus "qnull" (R "checks" "qnull" "schema.json") (R "checks" "qnull" "queries.json")
                                          (seed-of (corpus-json (R "checks" "qnull" "corpus.json") 'seed))
                                          (cases-of (corpus-json (R "checks" "qnull" "corpus.json") 'cases)))))
   (list "qcoll" (lambda () (query-corpus "qcoll" (R "checks" "qcoll" "schema.json") (R "checks" "qcoll" "queries.json")
                                          (seed-of (corpus-json (R "checks" "qcoll" "corpus.json") 'seed))
                                          (cases-of (corpus-json (R "checks" "qcoll" "corpus.json") 'cases)))))
   (list "l2supp" (lambda () (query-corpus "l2supp" (R "lang" "shen" "kx" "l2" "q-schema.json") (R "lang" "shen" "kx" "l2" "q-queries.json")
                                           (seed-of (corpus-json (R "lang" "shen" "kx" "l2" "q-corpus.json") 'seed))
                                           (cases-of (corpus-json (R "lang" "shen" "kx" "l2" "q-corpus.json") 'cases)))))
   ;; G2S-06′b: the pagination corpora (checks/qpage: the 2002-row pages table; its PostgreSQL twin's
   ;; enum and collated keys) and the aggregate corpus (checks/qagg)
   (list "qpage" (lambda () (query-corpus "qpage" (R "checks" "qpage" "schema.json") (R "checks" "qpage" "queries.json")
                                          (seed-of (corpus-json (R "checks" "qpage" "corpus.json") 'seed))
                                          (cases-of (corpus-json (R "checks" "qpage" "corpus.json") 'cases)))))
   (list "qpagepg" (lambda () (query-corpus "qpagepg" (R "checks" "qpage" "pg-schema.json") (R "checks" "qpage" "pg-queries.json")
                                            (seed-of (corpus-json (R "checks" "qpage" "pg-corpus.json") 'seed))
                                            (cases-of (corpus-json (R "checks" "qpage" "pg-corpus.json") 'cases)))))
   (list "qagg" (lambda () (query-corpus "qagg" (R "checks" "qagg" "schema.json") (R "checks" "qagg" "queries.json")
                                         (seed-of (corpus-json (R "checks" "qagg" "corpus.json") 'seed))
                                         (cases-of (corpus-json (R "checks" "qagg" "corpus.json") 'cases)))))
   (list "c7" (lambda () (query-corpus "c7" (R "lang" "shen" "kx" "l2" "c7-schema.json") (R "lang" "shen" "kx" "l2" "c7-queries.json")
                                       (seed-of (corpus-json (R "lang" "shen" "kx" "l2" "c7-corpus.json") 'seed))
                                       (cases-of (corpus-json (R "lang" "shen" "kx" "l2" "c7-corpus.json") 'cases))
                                       #:module (R "specs" "c7-shaped.g2s.shen"))))
   (list "qstrict" (lambda () (dml-corpus "qstrict" (R "checks" "qstrict" "schema.json") (R "checks" "qstrict" "corpus.json") #:suite 'strict)))
   (list "qlock" (lambda () (dml-corpus "qlock" (R "checks" "qstrict" "schema.json") (R "checks" "qlock" "corpus.json") #:suite 'lock)))
   (list "qtx" (lambda () (dml-corpus "qtx" (R "checks" "qtx" "schema.json") (R "checks" "qtx" "corpus.json") #:suite 'tx)))
   (list "l2strict" (lambda () (dml-corpus "l2strict" (R "checks" "qstrict" "schema.json") (R "lang" "shen" "kx" "l2" "strict-corpus.json") #:suite 'strict)))
   (list "l2tx" (lambda () (dml-corpus "l2tx" (R "checks" "qtx" "schema.json") (R "lang" "shen" "kx" "l2" "tx-corpus.json") #:suite 'tx)))))

(define (prep out)
  (make-directory* out)
  (for ([c corpora])
    (define id (car c))
    (define-values (module data expected skips names) ((cadr c)))
    (with-output-to-file (build-path out (format "~a.g2s.shen" id)) #:exists 'truncate (lambda () (write-string module)))
    (with-output-to-file (build-path out (format "~a.data.shen" id)) #:exists 'truncate (lambda () (write-string data) (newline)))
    (with-output-to-file (build-path out (format "~a.expected" id)) #:exists 'truncate
      (lambda () (for ([l expected]) (displayln l))))
    (with-output-to-file (build-path out (format "~a.names" id)) #:exists 'truncate
      (lambda () (for ([n names]) (displayln n))))
    (printf "L2-CORPUS ~a cases=~a\n" id (length names))
    (for ([s skips]) (printf "L2-SKIP ~a ~a\n" id s))))

;; ---------------------------------------------------------------- DX
(define dx-modules
  (list (list "c7" (list (R "specs" "c7-shaped.g2s.shen")))
        (list "kx" (list (R "lang" "shen" "kx" "prelude.kx.shen")
                         (R "lang" "shen" "kx" "cases" "defn-fits-pass.kx.shen")
                         (R "lang" "shen" "kx" "cases" "defn-plus-pass.kx.shen")))))
(define (int-bounds lo hi full?)
  (define cs (if full?
                 (list lo (+ lo 1) -1 0 1 (- (expt 2 31) 1) (expt 2 31) (- (expt 2 31)) (- -1 (expt 2 31)) (- hi 1) hi)
                 (list lo -1 0 1 hi)))
  (remove-duplicates (filter (lambda (v) (<= lo v hi)) cs)))
(define (dx-args types t full?)
  (define (lit v) (match v [(list 'min n) n] [(list 'max n) n] [n n]))
  (define (opt k os d) (or (for/first ([o os] #:when (and (pair? o) (eq? (car o) k))) (cadr o)) d))
  (match t
    ['i64 (int-bounds (- (expt 2 63)) (- (expt 2 63) 1) full?)]
    [(list 'int w 'signed os ...) (int-bounds (opt 'min os (- (expt 2 (- w 1)))) (opt 'max os (- (expt 2 (- w 1)) 1)) full?)]
    [(list 'int w 'unsigned os ...) (int-bounds (opt 'min os 0) (opt 'max os (- (expt 2 (min w 63)) 1)) full?)]
    [(list 'newtype u) (dx-args types u full?)]
    [(list 'option u) (cons '(none) (for/list ([v (dx-args types u full?)]) (list 'some v)))]
    [(or 'bool 'boolean) '(#t #f)]
    [(list 'text _ ...) '("" "x")]
    [(list 'bool _ ...) '(#t #f)]
    [(? symbol? n) (cond [(assq n types) => (lambda (d) (dx-args types (cdr d) full?))]
                         [else (error 'l2-diff "dx: no argument values for type ~a" n)])]
    [_ (error 'l2-diff "dx: no argument values for type ~s" t)]))
(define (dx-val v)
  (match v
    [(? exact-integer? n) (shen-int n)]
    [#t "true"] [#f "false"]
    [(? string? s) (format "~s" s)]
    [(list 'none) "[none]"]
    [(list 'some x) (sl "some" (dx-val x))]))
(define (cartesian ls) (if (null? ls) '(()) (for*/list ([x (car ls)] [r (cartesian (cdr ls))]) (cons x r))))
(define (dx out)
  (make-directory* out)
  (for ([m dx-modules])
    (define id (car m))
    (define text (string-append* (for/list ([f (cadr m)]) (string-append (file->string f) "\n"))))
    (define mod (build-path out (format "dx-~a.g2s.shen" id)))
    (with-output-to-file mod #:exists 'truncate (lambda () (write-string text)))
    (define forms (sir-module-forms (dsl-read-file mod)))
    (define types (for/list ([f forms] #:when (and (pair? f) (eq? (car f) 'type))) (cons (cadr f) (caddr f))))
    (define fns (for/list ([f forms] #:when (and (pair? f) (eq? (car f) 'fn))) f))
    (define calls
      (append*
       (for/list ([f fns])
         (match-define (list 'fn name (list 'sig (list 'args ts ...) _) _ ...) f)
         (for/list ([as (cartesian (for/list ([t ts]) (dx-args types t (<= (length ts) 2))))])
           (sl* (cons (symbol->string name) (map dx-val as)))))))
    (with-output-to-file (build-path out (format "dx-~a.data.shen" id)) #:exists 'truncate
      (lambda () (printf "(set dx.cases ~a)\n" (sl* calls))))
    (with-output-to-file (build-path out (format "dx-~a.fns" id)) #:exists 'truncate
      (lambda () (for ([f fns]) (displayln (cadr f)))))
    (printf "DX-CORPUS ~a defns=~a calls=~a\n" id (length fns) (length calls))))

(module+ main
  (require racket/cmdline)
  (command-line #:program "l2-diff"
                #:args (mode out)
                (case mode
                  [("prep") (prep (path->complete-path out))]
                  [("dx") (dx (path->complete-path out))]
                  [else (error 'l2-diff "mode prep | dx")])))
