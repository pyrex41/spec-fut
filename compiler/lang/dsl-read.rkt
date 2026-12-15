#lang racket/base
;; dsl-read: the Racket reader of a `g2s 1` module, bytes -> S-IR (G2S-04a; G2S-DESIGN §0.3, §2.1-2.3,
;; §2.6; G2S-DAG row G2S-04a). tcb-report class: checked (R-TCB, ratified 2026-12-08: a `checked`
;; member may carry meaning). Differential: G-READ, compiler/lang/g2s-kx.rkt --suite gread (the Shen
;; reader lang/shen/kernel/sir.shen must print byte-identical S-IR for every synthetic module).
;; Mutants: checks/mutants/RD-1.patch (an `and` conjunct dropped), RD-3.patch (a defn's first two
;; clauses swapped), RD-7.patch (this printer nests a 3-conjunct `and`).
;; S-IR -> typed core (G2S-04b, section at the end): differential compiler/lang/g2s-kx.rkt --suite
;; core; mutants RD-4.patch (coverage dropped), RD-5.patch (call-cycle check dropped), DV-1.patch
;; (K-IR availability check dropped).
;;
;; Reading. The bytes are tokenized by g2s-lint.rkt's tokenize+parse, whose token boundaries are the
;; pinned 43.7 reader's (see its header). Any finding of the tokenizer (a lexical error, a numeric
;; token other than -?[0-9]+, an integer beyond +-(2^61-1), c# in a string, ...) is a read error.
;; The tree is the one Shen's reader builds: ( ) gives a list, [a b] the cons form
;; (cons a (cons b ())) and [a b | c] (cons a (cons b c)) (| only inside [ ], after at least one item
;; and before exactly one), and { ... } is spliced as the symbols { and }. Every top-level datum must
;; be a list headed by a `top` row of the construct table. The result records
;; the sha256 of the source bytes (G2S-R4: an obligation names the source its IR came from).
;;
;; The S-IR of a module: one S-IR form per top-level form, in source order, by these rules
;; (sir.shen implements the same ones; G-READ compares the two):
;;   R1 (syntax (N P ...) B) defines template N for the forms after it and yields no S-IR form. A
;;      malformed or duplicate syntax form is an error.
;;   R2 an op form is template-expanded: a list (N A ...) whose head is a template defined before the
;;      op is replaced by B with every symbol P replaced by its A (pure substitution, K5), outermost
;;      first, and the result is expanded again. This is where the typing leg expands (forms.shen
;;      expands op statements, with the templates stored so far). A template use in any other form
;;      (except defn and deviation), a use before the template's definition, wrong arity, or more
;;      than 32 nested instantiations, is an error.
;;   R3 a deviation form is kept as written: its replace targets match the op as written, before
;;      expansion (DSL-KERNEL K11), so expanding them would change what they match.
;;   R4 (defn N { T1 --> ... --> Tn --> R } clause ...) becomes
;;      (fn N (sig (args T1 ... Tn) R) (clause (pats P1 ... Pn) B) ...), where each clause is
;;      P1 ... Pn -> B [where G] in the source and a guard adds (where G) after B. The defn body is
;;      native Shen and is not template-expanded. A defn needs at least one clause.
;;   R5 (type N (enum [(storage S)] C ...)) becomes (type N (enum [(storage S)] (cases C ...))), cases in
;;      declaration order (with mysql-enum the order is the meaning, A9).
;;   R6 each form is printed canonically (the construct table's canonical-sir section, G2S-DESIGN
;;      §2.3): flat n-ary and/or, nested single-binding let, (ctor tag args ...) for constructor heads
;;      and bare constructor symbols, decimal integers, text as (text cp ...), single spaces. Cons
;;      forms are first turned back into lists (printer.shen's g2s.uncons). Canonicalization is
;;      g2s-table.rkt's sir-canonical; sir->string prints.
;;
;;   racket compiler/lang/dsl-read.rkt FILE   -> stdout "SIR <form>" per form, then "SIR-END <n>";
;;                                               stderr "dsl-read: FILE sha256=H forms=N"
;;   racket compiler/lang/dsl-read.rkt --props   -> the Shen props the Shen reader loads (g2s.sir-*)
;;   racket compiler/lang/dsl-read.rkt --core FILE -> "DEFN <name> covered|rejected <detail>" per defn,
;;                                               then "CORE <machine> <jsexpr>" per machine (exit 1 if
;;                                               the module has no typed core)
(require racket/list racket/string racket/match racket/file racket/runtime-path file/sha1 "g2s-table.rkt" "g2s-lint.rkt")
(provide (struct-out sir-module) (struct-out exn:fail:dsl-read) (struct-out sir-core)
         dsl-read dsl-read-file sir->string sir-props-text top-heads
         dsl-core defn-verdicts kir-word-heads)

(struct exn:fail:dsl-read exn:fail ())
(define (fail fmt . xs)
  (raise (exn:fail:dsl-read (string-append "dsl-read: " (apply format fmt xs)) (current-continuation-marks))))
(define (short x) (let ([s (sir->string x)]) (if (> (string-length s) 120) (string-append (substring s 0 120) " ...") s)))

;; sha256: hex of the source bytes; forms: canonical S-IR datums; lines: their printed bytes
(struct sir-module (sha256 forms lines) #:transparent)

(define (top-heads t)
  (remove-duplicates (for/list ([r (table-rows t)] #:when (and (eq? (row-ctx r) 'top) (not (eq? (row-head r) '-))))
                       (row-head r))))

;; ---------------------------------------------------------------- bytes -> datums
(define (read-datums text t)
  (define nodes (tokenize+parse text (lambda (code line fmt . a) (fail "line ~a: ~a: ~a" line code (apply format fmt a)))
                                (car (kernel-ref t 'lint-bound))))
  (unless nodes (fail "unreadable module"))
  (items nodes))
(define (items nodes)
  (append* (for/list ([n nodes])
             (case (vector-ref n 0)
               [(brace) (append '(|{|) (items (vector-ref n 2)) '(|}|))]
               [(bar) (fail "line ~a: | outside [ ]" (vector-ref n 1))]
               [else (list (datum n))]))))
(define (datum n)
  (case (vector-ref n 0)
    [(paren) (items (vector-ref n 2))]
    [(bracket)
     (define-values (front back) (splitf-at (vector-ref n 2) (lambda (k) (not (eq? (vector-ref k 0) 'bar)))))
     (define xs (items front))
     (define tl (cond [(null? back) '()]
                      [(and (pair? xs) (= (length back) 2) (not (memq (vector-ref (cadr back) 0) '(bar brace))))
                       (datum (cadr back))]
                      [else (fail "line ~a: malformed [ ... | ... ]" (vector-ref n 1))]))
     (foldr (lambda (x acc) (list 'cons x acc)) tl xs)]
    [else (vector-ref n 2)]))

;; ---------------------------------------------------------------- the module rules
(define (dsl-read text #:table [t (read-table)])
  (define bs (if (bytes? text) text (string->bytes/utf-8 text)))
  (define forms (read-datums (if (bytes? text) (bytes->string/utf-8 text (integer->char #xFFFD)) text) t))
  (define tops (top-heads t))
  (for ([f forms])
    (unless (and (pair? f) (memq (car f) tops)) (fail "top-level form ~a has no `top` row" (short f))))
  (define ts (templates forms))
  (define sir (for/list ([f forms] [i (in-naturals)] #:unless (eq? (car f) 'syntax))
                (sir-canonical t (uncons (form ts i f)))))
  (sir-module (bytes->hex-string (sha256-bytes bs)) sir (map sir->string sir)))
(define (dsl-read-file path #:table [t (read-table)]) (dsl-read (file->bytes path) #:table t))

;; R1: templates, as (N Ps B I), I the index of the syntax form
(define (templates forms)
  (for/fold ([ts '()] #:result (reverse ts)) ([f forms] [i (in-naturals)] #:when (eq? (car f) 'syntax))
    (match f
      [(list 'syntax (cons (? symbol? n) (? list? ps)) b)
       (when (assq n ts) (fail "duplicate syntax ~a" n))
       (cons (list n ps b i) ts)]
      [_ (fail "malformed syntax ~a" (short f))])))

(define (form ts i f)
  (case (car f)
    [(deviation) f]
    [(defn) (defn-sir f)]
    [(op) (expand ts i 0 f)]
    [else (no-use ts f f) (shape f)]))

;; R2: template expansion (op forms only)
(define (expand ts i d x)
  (cond
    [(> d 32) (fail "template expansion deeper than 32 at ~a" (short x))]
    [(pair? x)
     (define tm (assq (car x) ts))
     (cond [(not tm) (map (lambda (a) (expand ts i d a)) x)]
           [(< (cadddr tm) i) (expand ts i (add1 d) (inst tm (cdr x) x))]
           [else (fail "template used before its definition ~a" (short x))])]
    [else x]))
(define (no-use ts x f)
  (when (pair? x)
    (when (assq (car x) ts) (fail "template used outside an op ~a" (short f)))
    (for ([a x]) (no-use ts a f))))
(define (inst tm as use)
  (match-define (list _ ps b _) tm)
  (unless (= (length ps) (length as)) (fail "template arity ~a" (short use)))
  (define al (map cons ps as))
  (let subst ([x b])
    (cond [(symbol? x) (let ([e (assq x al)]) (if e (cdr e) x))]
          [(pair? x) (map subst x)]
          [else x])))

;; R5: enum cases as one node
(define (shape f)
  (match f
    [(list 'type n (cons 'enum cs))
     (list 'type n (match cs
                     [(cons (list 'storage s) rest) (list 'enum (list 'storage s) (cons 'cases rest))]
                     [_ (list 'enum (cons 'cases cs))]))]
    [_ f]))

;; R4: defn capture
(define (defn-sir f)
  (match f
    [(list* 'defn (? symbol? n) '|{| r)
     (define-values (sig rest) (splitf-at r (lambda (x) (not (eq? x '|}|)))))
     (when (null? rest) (fail "defn signature without } ~a" (short f)))
     (define ts (arrows sig f))
     (define args (drop-right ts 1))
     (define cs (clauses (length args) (cdr rest) f))
     (when (null? cs) (fail "defn without clauses ~a" n))
     (list* 'fn n (list 'sig (cons 'args args) (last ts)) cs)]
    [_ (fail "malformed defn ~a" (short f))]))
;; T1 --> T2 --> ... --> R  =>  (T1 T2 ... R)
(define (arrows sig f)
  (match sig
    [(list t) #:when (not (eq? t '-->)) (list t)]
    [(list* t '--> more) #:when (not (eq? t '-->)) (cons t (arrows more f))]
    [_ (fail "malformed defn signature ~a" (short f))]))
(define (clauses k toks f)
  (cond
    [(null? toks) '()]
    [else
     (unless (and (>= (length toks) k) (not (ormap (lambda (p) (memq p '(-> <- where))) (take toks k))))
       (fail "malformed defn patterns ~a" (short f)))
     (define ps (take toks k))
     (match (drop toks k)
       [(list* '-> b 'where g more) (cons (list 'clause (cons 'pats ps) b (list 'where g)) (clauses k more f))]
       [(list* '-> b more) (cons (list 'clause (cons 'pats ps) b) (clauses k more f))]
       [_ (fail "malformed defn clause ~a" (short f))])]))

;; printer.shen's g2s.uncons: a cons form whose tail reads back as a list becomes that list
(define (uncons x)
  (match x
    [(list 'cons a b) (let ([u (uncons b)]) (if (list? u) (cons (uncons a) u) (list 'cons (uncons a) u)))]
    [(? pair?) (map uncons x)]
    [_ x]))

;; ---------------------------------------------------------------- the Racket canonical printer
(define (sir->string x)
  (cond [(null? x) "()"]
        [(pair? x) (string-append "(" (string-join (map sir->string x) " ") ")")]
        [(string? x) (sir->string (cons 'text (map char->integer (string->list x))))]
        [else (format "~a" x)]))

;; the props the Shen reader loads: the canonical heads and the top-level heads, from the table
(define (sir-props-text t)
  (define cs (table-canonical t))
  (define (lst xs) (string-join (map (lambda (x) (format "~a" x)) xs) " "))
  (string-append
   (format "(set g2s.sir-flat [~a])\n" (lst (cdr (assq 'flat-nary cs))))
   (format "(set g2s.sir-lets [~a])\n" (lst (cdr (assq 'nested-let cs))))
   (format "(set g2s.sir-ctors [~a])\n" (lst (map row-head (filter row-ctor? (table-rows t)))))
   (format "(set g2s.sir-tops [~a])\n" (lst (top-heads t)))))

;; ---------------------------------------------------------------- S-IR -> typed core (G2S-04b)
;; The typed core is the jsexpr G2-13's kir-sig reads (G2-LANGUAGE shapes, INTEGRATION §2-3 option
;; A): a machine (K10) becomes {signature, transitions[, types]}; ops and queries pass through to
;; their own consumers (G2-34 op-elab, q-compiler), which do not exist yet. A defn is not a core
;; form: it is inlined at each call as an `if` chain over words (G2-DESIGN §2.3).
;;   Values. Each type erases to words: i64, (int ...), (newtype (int ...)) and enum: one int word;
;;   boolean: one bool word; (option T): a tag word (none 0, some 1) then T's words; any other type
;;   is opaque (no words; a pattern may bind it, a body may not use it).
;;   Body forms. A head is admitted iff the construct table gives it K-IR availability
;;   (defn-admissible?, the operators section; DV-1): add sub eq ne le gt and -> + - = != <= > and;
;;   lt ge -> argument swap onto > <=; or not -> if (kir-rules.rkt's derivations, G2-14); if per
;;   word; let by substitution; some-is -> tag = 1 and payload = v; (k.fits? e T) -> lo <= e <= hi
;;   of int type T; get put sum -> get set sum (machines). A negative literal is (- 0 n), (i64 "d")
;;   its integer. Calls to defns are inlined. Anything else is rejected.
;;   Clauses. Patterns: _, a variable (upper-case initial), an integer, true/false, (ctor none),
;;   (ctor some P). A clause tests its patterns and then its guard; the chain is
;;   (if c1 b1 (if c2 b2 ... bn)), the last clause untested, which coverage makes sound.
;;   Coverage (RD-4; Racket alone, G2S-DESIGN §2.5): the unguarded clauses must be exhaustive over
;;   the closed kernel types (Maranget's usefulness of the all-wildcard row; integer literals never
;;   complete a type). A guarded clause covers nothing.
;;   Termination (RD-5): the defn call graph must be acyclic.
;;   Check: every word of a covered defn uses only + - = != <= > and if (kir-word-heads), integers
;;   >= 0, #t, #f and argument names.
;;   Machine clauses: (state (F (array T N) [(diag D)] [(conserved X)]) ...) (selector N [T])
;;   (input (N T) ...) (reject n) (contracts (C k) ...) (transition N (guard e) [(update (F e) ...)]
;;   (contract C) [(effects tok|(tok x) ...)]); the signature keys are D§2.1's. A bare effect token
;;   names the transaction "tx" (protocol-rules.rkt default-effects); a field not updated keeps its
;;   name as the column (identity). i64 means no bounds (full int64); a named type is emitted in
;;   `types` and referenced, an inline type is emitted inline.
(struct sir-core (sha256 machines defns) #:transparent)    ; machines ((name . jsexpr) ...)
(define kir-word-heads '("+" "-" "=" "!=" "<=" ">" "and" "if"))
(define int64-hi (sub1 (expt 2 63)))

(define (type-env forms)
  (for/hasheq ([f forms] #:when (match f [(list 'type (? symbol?) _) #t] [_ #f])) (values (cadr f) (caddr f))))
;; class: (int lo hi) | bool | (opt C) | (arr) | opaque
(define (tclass tys t [seen '()])
  (match t
    ['i64 `(int ,(- (expt 2 63)) ,int64-hi)]
    ['boolean 'bool]
    [(? symbol?) (when (memq t seen) (fail "type ~a is cyclic" t))
                 (tclass tys (hash-ref tys t (lambda () (fail "unknown type ~a" t))) (cons t seen))]
    [(list* 'int (? exact-integer? w) s opts)
     (define lo0 (if (eq? s 'signed) (- (expt 2 (sub1 w))) 0))
     (define hi0 (min int64-hi (sub1 (expt 2 (if (eq? s 'signed) (sub1 w) w)))))
     `(int ,(opt-int opts 'min lo0) ,(opt-int opts 'max hi0))]
    [(list 'newtype u) (tclass tys u seen)]
    [(list* 'enum _) `(int ,(- (expt 2 63)) ,int64-hi)]
    [(list 'option u) `(opt ,(tclass tys u seen))]
    [_ 'opaque]))
(define (opt-int opts k d)
  (match (assq k (filter pair? opts)) [#f d] [(list _ v) (int-of v)] [x (fail "bad ~a ~a" k (short x))]))
(define (int-of v)
  (match v
    [(? exact-integer?) v]
    [(list 'i64 (? string? s)) (let ([n (and (regexp-match? #px"^-?[0-9]+$" s) (string->number s 10))])
                                 (unless (and (exact-integer? n) (<= (- (expt 2 63)) n int64-hi)) (fail "bad i64 ~s" s)) n)]
    [_ (fail "not an integer: ~a" (short v))]))
(define (lit n) (cond [(>= n 0) n] [(= n (- (expt 2 63))) (list "-" (list "-" 0 int64-hi) 1)] [else (list "-" 0 (- n))]))
(define (nwords c) (match c [(list 'opt u) (add1 (nwords u))] ['opaque 0] [_ 1]))
(define (zeros c) (match c [(list 'opt u) (cons 0 (zeros u))] ['opaque '()] ['bool '(#f)] [_ '(0)]))
(define (same-class? a b)
  (match* (a b) [((list 'int _ _) (list 'int _ _)) #t] [((list 'opt x) (list 'opt y)) (same-class? x y)]
    [(x y) (equal? x y)]))
(define (fresh-words c base)
  (match c
    [(list 'opt u) (cons (format "~a.tag" base) (fresh-words u (format "~a.1" base)))]
    ['opaque '()]
    [_ (list base)]))

;; ctx (cx): tys (type env), fns (name -> fn S-IR), t (table), depth (inline depth)
(struct ctx (tys fns t depth))
(define (want-class! want v e)
  (when (and want (not (same-class? want (car v)))) (fail "type mismatch at ~a: ~a, want ~a" (short e) (car v) want))
  (if want (cons want (cdr v)) v))
(define (int1 cx env e) (let ([v (ex cx env e #f)]) (unless (eq? (car (car v)) 'int) (fail "not an int: ~a" (short e))) (cadr v)))
(define (bool1 cx env e) (let ([v (ex cx env e #f)]) (unless (eq? (car v) 'bool) (fail "not a boolean: ~a" (short e))) (cadr v)))
(define (arr1 cx env e) (let ([v (ex cx env e #f)]) (unless (equal? (car v) '(arr)) (fail "not an array: ~a" (short e))) (cadr v)))
(define (if-words c a b) (for/list ([x (cdr a)] [y (cdr b)]) (list "if" c x y)))
(define I64 `(int ,(- (expt 2 63)) ,int64-hi))

;; ex: S-IR expression -> value (class . words)
(define (ex cx env e want)
  (define (int2 op a b) (list I64 (list op (int1 cx env a) (int1 cx env b))))
  (define (cmp op a b) (list 'bool (list op (int1 cx env a) (int1 cx env b))))
  (want-class!
   want
   (match e
     [(? exact-integer?) (list I64 (lit e))]
     [(list 'i64 _) (list I64 (lit (int-of e)))]
     ['true '(bool #t)] ['false '(bool #f)]
     [(? symbol?) (define v (hash-ref env e (lambda () (fail "unbound name ~a" e))))
                  (when (eq? (car v) 'opaque) (fail "~a has a type with no words (opaque); a body may not use it" e))
                  v]
     [(list 'ctor 'none) (unless (and want (eq? (car want) 'opt)) (fail "none needs an option type"))
                         (cons want (zeros want))]
     [(list 'ctor 'some x) (unless (and want (eq? (car want) 'opt)) (fail "some needs an option type"))
                           (list* want 1 (cdr (ex cx env x (cadr want))))]
     [(cons (? symbol? h) args)
      (cond
        [(hash-ref (ctx-fns cx) h #f)
         => (lambda (f)
              (unless (= (length args) (length (fn-args f))) (fail "~a takes ~a arguments: ~a" h (length (fn-args f)) (short e)))
              (inline cx f (for/list ([a args] [ty (fn-args f)]) (ex cx env a (tclass (ctx-tys cx) ty)))))]
        [(not (defn-admissible? (ctx-t cx) h))
         (fail "~a has no K-IR availability (construct table operators~a; DV-1)" h (if (memq h (table-banned (ctx-t cx))) ", banned in defn" ""))]
        [else
         (match (cons h args)
           [(list 'add a b) (int2 "+" a b)] [(list 'sub a b) (int2 "-" a b)]
           [(list 'eq a b) (cmp "=" a b)] [(list 'ne a b) (cmp "!=" a b)]
           [(list 'le a b) (cmp "<=" a b)] [(list 'gt a b) (cmp ">" a b)]
           [(list 'lt a b) (cmp ">" b a)] [(list 'ge a b) (cmp "<=" b a)]
           [(list* 'and (? pair? xs)) (list 'bool (cons "and" (for/list ([x xs]) (bool1 cx env x))))]
           [(list* 'or (? pair? xs)) (list 'bool (let loop ([xs xs]) (if (null? (cdr xs)) (bool1 cx env (car xs))
                                                                         (list "if" (bool1 cx env (car xs)) #t (loop (cdr xs))))))]
           [(list 'not a) (list 'bool (list "if" (bool1 cx env a) #f #t))]
           [(list 'if c a b) (define va (ex cx env a want)) (define vb (ex cx env b (or want (car va))))
                             (cons (car va) (if-words (bool1 cx env c) va vb))]
           [(list 'let (? symbol? x) v b) (ex cx (hash-set env x (ex cx env v #f)) b want)]
           [(list 'some-is x v) (define o (ex cx env x #f))
                                (unless (and (eq? (car (car o)) 'opt) (eq? (car (cadr (car o))) 'int)) (fail "some-is needs an option of an int: ~a" (short e)))
                                (list 'bool (list "and" (list "=" (cadr o) 1) (list "=" (caddr o) (int1 cx env v))))]
           [(list 'k.fits? x ty) (match (tclass (ctx-tys cx) ty)
                                   [(list 'int lo hi) (define w (int1 cx env x)) (list 'bool (list "and" (list "<=" (lit lo) w) (list "<=" w (lit hi))))]
                                   [c (fail "k.fits? needs an int type, ~a is ~a" ty c)])]
           [(list 'get a i) (list I64 (list "get" (arr1 cx env a) (int1 cx env i)))]
           [(list 'put a i v) (list '(arr) (list "set" (arr1 cx env a) (int1 cx env i) (int1 cx env v)))]
           [(list 'sum a) (list I64 (list "sum" (arr1 cx env a)))]
           [_ (fail "no typed-core form for ~a" (short e))])])]
     [_ (fail "no typed-core form for ~a" (short e))])
   e))

;; defns: (fn N (sig (args T ...) R) (clause (pats P ...) B [(where G)]) ...)
(define (fn-args f) (cdr (cadr (caddr f))))
(define (fn-result f) (caddr (caddr f)))
(define (fn-clauses f) (cdddr f))
(define (inline cx f vals)
  (when (> (ctx-depth cx) 64) (fail "inline depth exceeded at ~a" (cadr f)))
  (unless (= (length vals) (length (fn-args f))) (fail "~a takes ~a arguments" (cadr f) (length (fn-args f))))
  (match-tree (struct-copy ctx cx [depth (add1 (ctx-depth cx))]) f vals))
;; a pattern against a value -> (values tests binds)
(define (pat p v)
  (match p
    ['_ (values '() '())]
    [(? symbol?) #:when (char-upper-case? (string-ref (symbol->string p) 0)) (values '() (list (cons p v)))]
    [(? exact-integer?) (unless (eq? (car (car v)) 'int) (fail "integer pattern on ~a" (car v)))
                        (values (list (list "=" (cadr v) (lit p))) '())]
    ['true (unless (eq? (car v) 'bool) (fail "true pattern on ~a" (car v))) (values (list (cadr v)) '())]
    ['false (unless (eq? (car v) 'bool) (fail "false pattern on ~a" (car v))) (values (list (list "if" (cadr v) #f #t)) '())]
    [(list 'ctor 'none) (unless (eq? (car (car v)) 'opt) (fail "none pattern on ~a" (car v)))
                        (values (list (list "=" (cadr v) 0)) '())]
    [(list 'ctor 'some q) (unless (eq? (car (car v)) 'opt) (fail "some pattern on ~a" (car v)))
                          (define-values (ts bs) (pat q (cons (cadr (car v)) (cddr v))))
                          (values (cons (list "=" (cadr v) 1) ts) bs)]
    [_ (fail "unsupported pattern ~a" (short p))]))
(define (conj ts) (match ts ['() #t] [(list t) t] [_ (cons "and" ts)]))
(define (match-tree cx f vals)
  (define rc (tclass (ctx-tys cx) (fn-result f)))
  (when (eq? rc 'opaque) (fail "defn ~a returns a type with no words (opaque)" (cadr f)))
  (define arms
    (for/list ([c (fn-clauses f)])
      (match c
        [(list* 'clause (cons 'pats ps) b g)
         (define-values (ts env)
           (for/fold ([ts '()] [env (hasheq)]) ([p ps] [v vals])
             (define-values (t2 b2) (pat p v))
             (for ([x b2]) (when (hash-ref env (car x) #f) (fail "~a bound twice in a clause of ~a" (car x) (cadr f))))
             (values (append ts t2) (for/fold ([e env]) ([x b2]) (hash-set e (car x) (cdr x))))))
         (define guard (match g ['() '()] [(list (list 'where e)) (list (bool1 cx env e))] [_ (fail "bad clause ~a" (short c))]))
         (list ps (null? guard) (conj (append ts guard)) (ex cx env b rc))])))
  (unless (exhaustive? (for/list ([a arms] #:when (cadr a)) (car a)) (length vals))
    (fail "defn ~a is not exhaustive (RD-4)" (cadr f)))
  (let chain ([as arms])
    (if (null? (cdr as)) (cadddr (car as))
        (cons rc (if-words (caddr (car as)) (cadddr (car as)) (chain (cdr as)))))))

;; coverage: is the all-wildcard row useful against the unguarded rows?
(define (phead p) (match p [(list 'ctor 'none) '(none . 0)] [(list 'ctor 'some _) '(some . 1)]
                    ['true '(true . 0)] ['false '(false . 0)] [(? exact-integer?) (cons p 0)] [_ #f]))
(define (psubs p) (match p [(list 'ctor 'some q) (list q)] [_ '()]))
(define (exhaustive? rows n)
  (not (useful? rows n)))
(define (useful? rows n)
  (let useful? ([rows rows] [n n])
    (cond
      [(zero? n) (null? rows)]
      [else
       (define hs (remove-duplicates (filter-map (lambda (r) (phead (car r))) rows)))
       (define fam (for/first ([s '(((none . 0) (some . 1)) ((true . 0) (false . 0)))]
                               #:when (andmap (lambda (h) (member h hs)) s)) s))
       (if fam
           (for/or ([h fam])
             (useful? (for/list ([r rows] #:when (or (not (phead (car r))) (equal? (phead (car r)) h)))
                        (append (if (phead (car r)) (psubs (car r)) (make-list (cdr h) '_)) (cdr r)))
                      (+ (cdr h) (sub1 n))))
           (useful? (for/list ([r rows] #:unless (phead (car r))) (cdr r)) (sub1 n)))])))
(define (fn-calls f fns)
  (remove-duplicates (let walk ([x (fn-clauses f)])
                       (cond [(and (symbol? x) (hash-ref fns x #f)) (list x)] [(pair? x) (append-map walk x)] [else '()]))))
;; the defns on a call cycle (RD-5): name -> the cycle as a list
(define (cycles fns)
  (for*/hash ([(n f) fns] [c (in-value (let dfs ([path (list n)])
                                          (for/or ([m (fn-calls (hash-ref fns (car path)) fns)])
                                            (cond [(eq? m n) (reverse (cons m path))]
                                                  [(memq m path) #f]
                                                  [else (dfs (cons m path))]))))]
              #:when c)
    (values n c)))
(define (check-words! ws heads)
  (for ([w ws])
    (let walk ([x w])
      (match x
        [(cons (? string? h) args) (unless (member h heads) (fail "word head ~a outside ~a" h heads)) (for-each walk args)]
        [(? exact-nonnegative-integer?) #:when (<= x int64-hi) (void)] [(? boolean?) (void)] [(? string?) (void)]
        [_ (fail "word ~a is not K-IR" x)]))))

;; per-defn verdicts: (name covered words) | (name rejected message), in source order
(define (defn-verdicts m #:table [t (read-table)])
  (define forms (sir-module-forms m))
  (define fns (for/hasheq ([f forms] #:when (eq? (car f) 'fn)) (values (cadr f) f)))
  (define cyc (cycles fns))
  (define c (ctx (type-env forms) fns t 0))
  (for/list ([f forms] #:when (eq? (car f) 'fn))
    (define n (cadr f))
    (with-handlers ([exn:fail:dsl-read? (lambda (e) (list n 'rejected (exn-message e)))]
                    [exn:misc:match? (lambda (e) (list n 'rejected (format "dsl-read: malformed defn ~a" n)))])
      (when (hash-ref cyc n #f) (fail "defn call cycle ~a (RD-5)" (string-join (map symbol->string (hash-ref cyc n)) " -> ")))
      (define v (inline c f (for/list ([ty (fn-args f)] [i (in-naturals)])
                              (define k (tclass (ctx-tys c) ty))
                              (cons k (fresh-words k (format "~a:~a" n i))))))
      (check-words! (cdr v) kir-word-heads)
      (list n 'covered (cdr v)))))

;; the typed core of a module; any rejected defn rejects the module
(define (dsl-core m #:table [t (read-table)])
  (define vs (defn-verdicts m #:table t))
  (for ([v vs] #:when (eq? (cadr v) 'rejected)) (fail "defn ~a rejected: ~a" (car v) (caddr v)))
  (define forms (sir-module-forms m))
  (define c (ctx (type-env forms) (for/hasheq ([f forms] #:when (eq? (car f) 'fn)) (values (cadr f) f)) t 0))
  (sir-core (sir-module-sha256 m)
            (for/list ([f forms] #:when (eq? (car f) 'machine))
              (with-handlers ([exn:misc:match? (lambda (e) (fail "malformed machine ~a" (short f)))])
                (cons (cadr f) (machine-core c f forms))))
            vs))

;; G2S-05b: a typed machine's expression -> the G2-LANGUAGE surface form kir-rules elaborates
;; (G2-LANGUAGE §10: K-IR forms plus case field record some none get_or enum). Head for head:
;; eq ne le gt add sub and if get put -> = != <= > + - and if get set; lt ge swap onto > <= (as for
;; words); (ctor none) (ctor some x) -> (none) (some x); get-or -> get_or; (enum T l) and
;; (field e f) keep their names; (case e (l v) ... [(else v)]) keeps its arms, an option's arms being
;; (ctor some v) and (ctor none v). A record is written (record (f e) ...) and needs its type from the
;; context (WANT: the element type of the put array, the output field or the slot's option payload):
;; it becomes (record "T" e ...) in T's declaration order, every field exactly once. Typing is
;; kir-rules' and kir-verify's; this is a spelling map. No defn call is admitted here.
(define (typed-surface c tn env ftypes e want)
  (define tys (ctx-tys c))
  (define (go e want)
    (define (sub x) (go x #f))
    (match e
      [(? exact-integer?) (lit e)]
      [(list 'i64 _) (lit (int-of e))]
      ['true #t] ['false #f]
      [(? symbol?) (unless (hash-ref env e #f) (fail "transition ~a: unbound name ~a" tn e)) (symbol->string e)]
      [(list 'ctor 'none) '("none")]
      [(list 'ctor 'some x) (list "some" (go x (match want [(list 'option u) u] [_ #f])))]
      [(list (and h (or 'eq 'ne 'le 'gt 'add 'sub)) a b)
       (list (cdr (assq h '((eq . "=") (ne . "!=") (le . "<=") (gt . ">") (add . "+") (sub . "-")))) (sub a) (sub b))]
      [(list 'lt a b) (list ">" (sub b) (sub a))]
      [(list 'ge a b) (list "<=" (sub b) (sub a))]
      [(list* 'and (? pair? xs)) (cons "and" (map sub xs))]
      [(list 'if x a b) (list "if" (sub x) (go a want) (go b want))]
      [(list 'get (? symbol? a) i) (list "get" (go a #f) (sub i))]
      [(list 'put (? symbol? a) i v) (list "set" (go a #f) (sub i) (go v (hash-ref ftypes a (lambda () (fail "transition ~a: put on ~a, not a state field" tn a)))))]
      [(list 'field x (? symbol? f)) (list "field" (sub x) (symbol->string f))]
      [(list 'get-or x d) (list "get_or" (sub x) (sub d))]
      [(list 'enum (? symbol? t) (? symbol? l)) (list "enum" (symbol->string t) (symbol->string l))]
      [(list* 'case x (? pair? arms))
       (list* "case" (sub x)
              (for/list ([a arms])
                (match a
                  [(list 'ctor (and l (or 'some 'none)) v) (list (symbol->string l) (go v want))]
                  [(list (? symbol? l) v) (list (symbol->string l) (go v want))]
                  [_ (fail "transition ~a: bad case arm ~a" tn (short a))])))]
      [(list* 'record (? pair? fs))
       (define tname (and (symbol? want) want))
       (define decl (and tname (match (hash-ref tys tname #f) [(list* 'record ds) ds] [_ #f])))
       (unless decl (fail "transition ~a: a record needs a named record type from its context: ~a" tn (short e)))
       (define given (for/list ([x fs]) (match x [(list (? symbol? n) v) (cons n v)] [_ (fail "transition ~a: bad record field ~a" tn (short x))])))
       (unless (and (= (length given) (length decl)) (andmap (lambda (d) (assq (car d) given)) decl))
         (fail "transition ~a: record ~a needs each field of ~a exactly once" tn (short e) (map car decl)))
       (list* "record" (symbol->string tname) (for/list ([d decl]) (go (cdr (assq (car d) given)) (cadr d))))]
      [_ (fail "transition ~a: no typed surface form for ~a" tn (short e))]))
  (go e want))

(define-runtime-path effect-sig-path "../effect-sig.rkt")
(define (machine-core c f forms)
  (match-define (list* 'machine (? symbol? name) cls) f)
  (define (one h [d #f]) (match (filter (lambda (x) (and (pair? x) (eq? (car x) h))) cls)
                           ['() (or d (fail "machine ~a: no ~a" name h))] [(list x) x] [_ (fail "machine ~a: two ~a" name h)]))
  (for ([x cls]) (unless (and (pair? x) (memq (car x) '(state selector input reject contracts transition outputs reject-values ports)))
                   (fail "machine ~a: unknown clause ~a" name (short x))))
  (define tys (ctx-tys c))
  (define used '())
  (define (jtype ty)                                     ; S-IR type -> G2-13 type (a name is referenced)
    (match ty
      [(? symbol?) (set! used (cons ty used)) (symbol->string ty)]
      [(list* 'int (? exact-integer? w) s opts)
       (for/fold ([h (hasheq 'int (hasheq 'bits w 'signed (eq? s 'signed)))]) ([o opts])
         (match o [(list (and k (or 'min 'max)) v) (hash-set h k (int-of v))] [_ (fail "bad int option ~a" (short o))]))]
      ;; G2S-05b (typed machines, G2-LANGUAGE §1 / G2-DESIGN §1.9 JSON shapes)
      [(list 'option u) (hasheq 'option (jtype u))]
      [(list* 'record (? pair? fs))
       (hasheq 'record (for/list ([x fs]) (match x [(list (? symbol? n) t (and p (or 'always 'nullable 'omittable))) (list (symbol->string n) (jtype t) (symbol->string p))]
                                             [_ (fail "machine ~a: bad record field ~a" name (short x))])))]
      [(list 'enum (list 'storage (and st (or 'int 'string))) (list* 'cases (? pair? cs)))
       (hasheq 'storage (symbol->string st)
               'enum (for/list ([x cs]) (match x [(list (? symbol? l) (? (if (eq? st 'int) exact-integer? string?) v)) (list (symbol->string l) v)]
                                          [_ (fail "machine ~a: bad enum case ~a (a ~a spelling)" name (short x) st)])))]
      [(list* 'enum-open (? pair? ls)) #:when (andmap symbol? ls) (hasheq 'enum_open (map symbol->string ls))]
      [(list 'date) (hasheq 'date (hasheq))]
      [(list (and k (or 'datetime 'timestamp)) (list 'fsp (? exact-nonnegative-integer? n))) (hasheq k (hasheq 'fsp n))]
      [_ (fail "machine ~a: no typed-core form for type ~a" name (short ty))]))
  (define (port n ty) (if (eq? ty 'i64) (hasheq 'name (symbol->string n)) (hasheq 'name (symbol->string n) 'type (jtype ty))))
  (define fields
    (match (one 'state)
      [(list* 'state fs)
       (for/list ([fd fs])
         (match fd
           [(list* (? symbol? fname) (list 'array ty (? exact-integer? len)) extra)
            (define base (if (eq? ty 'i64) (hasheq 'min (- (expt 2 63)) 'max int64-hi) (hasheq 'type (jtype ty))))
            (for/fold ([h (hash-set* base 'name (symbol->string fname) 'len len)]) ([x extra])
              (match x [(list 'diag (? symbol? d)) (hash-set h 'diag (symbol->string d))]
                       [(list 'conserved (? symbol? d)) (hash-set h 'conserved (hasheq 'delta (symbol->string d)))]
                       [_ (fail "state field ~a: unknown clause ~a" fname (short x))]))]
           [_ (fail "machine ~a: bad state field ~a" name (short fd))]))]))
  (define selector (match (one 'selector) [(list 'selector (? symbol? n)) (port n 'i64)] [(list 'selector (? symbol? n) ty) (port n ty)]
                     [x (fail "bad selector ~a" (short x))]))
  (define inputs (match (one 'input '(input)) [(list* 'input ps) (for/list ([p ps]) (match p [(list (? symbol? n) ty) (port n ty)] [_ (fail "bad input ~a" (short p))]))]))
  (define reject (match (one 'reject) [(list 'reject n) (int-of n)] [x (fail "bad reject ~a" (short x))]))
  (define contracts (match (one 'contracts) [(list* 'contracts cs) (for/hasheq ([x cs]) (match x [(list (? symbol? k) v) (values k (int-of v))] [_ (fail "bad contract ~a" (short x))]))]))
  ;; G2S-05b: output fields, reject values and ports (D§2.1 output.fields, reject_values, effects.ports)
  (define outs (match (one 'outputs '(outputs)) [(list* 'outputs os) (for/list ([o os]) (match o [(list (? symbol? n) t) (cons n t)] [_ (fail "bad output ~a" (short o))]))]))
  (define reject-values (match (one 'reject-values '(reject-values))
                          [(list* 'reject-values rs) (for/hasheq ([x rs]) (match x [(list (? symbol? k) v) #:when (assq k outs) (values k (int-of v))]
                                                                             [_ (fail "bad reject value ~a" (short x))]))]))
  (define ports (match (one 'ports '(ports))
                  [(list 'ports (? symbol? ps) ...)
                   (if (null? ps) '()
                       (let ([all (hash-ref ((dynamic-require effect-sig-path 'sir->ports) forms) 'ports)])
                         (for/list ([p ps]) (or (findf (lambda (h) (equal? (hash-ref h 'name) (symbol->string p))) all)
                                                (fail "machine ~a: no port ~a" name p)))))]
                  [x (fail "bad ports ~a" (short x))]))
  (for* ([p ports] [o (hash-ref p 'ops)] [k '(in out)])   ; a port op's named types enter `types`
    (define t (hash-ref o k))
    (when (and (string? t) (hash-ref tys (string->symbol t) #f)) (jtype (string->symbol t))))
  ;; the port ops that erase to request slots: ((port op in-type m) ...) in declaration order
  (define slot-ops (for*/list ([p ports] [o (hash-ref p 'ops)] #:when (hash-ref o 'max_per_step #f))
                     (list (hash-ref p 'name) (hash-ref o 'op) (hash-ref o 'in) (hash-ref o 'max_per_step))))
  ;; typed: any non-int state, selector or input type, or any output or port; its rows are G2-LANGUAGE
  ;; surface forms that kir-rules elaborates (typed-surface), not words
  (define typed? (or (pair? outs) (pair? ports)
                     (for/or ([t (append (for/list ([fd (cdr (one 'state))]) (match fd [(list* _ (list 'array ty _) _) ty] [_ 'i64]))
                                         (match (one 'selector) [(list 'selector _ ty) (list ty)] [_ '()])
                                         (match (one 'input '(input)) [(list* 'input ps) (for/list ([p ps]) (if (pair? p) (cadr p) 'i64))]))])
                       (not (eq? (car (let ([k (tclass tys t)]) (if (pair? k) k (list k)))) 'int)))))
  (define fnames (for/list ([fd fields]) (string->symbol (hash-ref fd 'name))))
  (define ftypes (for/hasheq ([fd (cdr (one 'state))]) (match fd [(list* n (list 'array ty _) _) (values n ty)])))
  (define env (for/fold ([e (for/hasheq ([n fnames]) (values n (list '(arr) (symbol->string n))))])
                        ([p (cons selector inputs)])
                (hash-set e (string->symbol (hash-ref p 'name)) (list I64 (hash-ref p 'name)))))
  (define rows
    (for/list ([x cls] #:when (eq? (car x) 'transition))
      (match-define (list* 'transition (? symbol? tn) tcls) x)
      (define (tone h [d #f]) (match (filter (lambda (y) (and (pair? y) (eq? (car y) h))) tcls)
                                ['() (or d (fail "transition ~a: no ~a" tn h))] [(list y) y] [_ (fail "transition ~a: two ~a" tn h)]))
      (for ([y tcls]) (unless (and (pair? y) (memq (car y) '(guard update contract effects out slots))) (fail "transition ~a: unknown clause ~a" tn (short y))))
      (define (sx e want) (typed-surface c tn env ftypes e want))
      (define guard (match (tone 'guard) [(list 'guard e) (if typed? (sx e #f) (bool1 c env e))]))
      (define ups (match (tone 'update '(update)) [(list* 'update us) us]))
      (for ([u ups]) (unless (and (list? u) (= (length u) 2) (memq (car u) fnames)) (fail "transition ~a: bad update ~a" tn (short u))))
      (define cols (for/list ([n fnames]) (match (assq n ups) [#f (symbol->string n)] [(list _ e) (if typed? (sx e #f) (arr1 c env e))])))
      (define contract (match (tone 'contract) [(list 'contract (? symbol? k)) (symbol->string k)] [y (fail "bad contract ~a" (short y))]))
      ;; an effect token: a bare symbol names the transaction "tx"; a list of symbols is the token as written
      (define effects (match (tone 'effects '(effects))
                        [(list* 'effects es) (for/list ([y es]) (match y [(? symbol?) (list (symbol->string y) "tx")]
                                                                     [(list (? symbol? a) (? symbol? bs) ..1) (map symbol->string (cons a bs))]
                                                                     [_ (fail "bad effect ~a" (short y))]))]))
      ;; G2S-05b: one expression per output field, then one array per slot port op (at most m option(in))
      (define out-es (match (tone 'out '(out))
                       [(list* 'out os)
                        (unless (equal? (map (lambda (o) (and (pair? o) (car o))) os) (map car outs))
                          (fail "transition ~a: (out ...) must give every output field once, in order ~a" tn (map car outs)))
                        (for/list ([o os] [d outs]) (sx (cadr o) (cdr d)))]))
      (define slots (match (tone 'slots '(slots))
                      [(list* 'slots ss)
                       (for ([x ss]) (unless (match x [(list* (? symbol? p) (? symbol? o) _) (for/or ([so slot-ops]) (equal? (take so 2) (map symbol->string (list p o))))] [_ #f])
                                       (fail "transition ~a: ~a names no port op with request slots" tn (short x))))
                       (for/list ([so slot-ops])
                         (define es (for/first ([x ss] #:when (equal? (map symbol->string (take x 2)) (take so 2))) (cddr x)))
                         (when (and es (> (length es) (cadddr so))) (fail "transition ~a: more than ~a slots for ~a" tn (cadddr so) (take so 2)))
                         (for/list ([e (or es '())]) (sx e `(option ,(string->symbol (caddr so))))))]))
      (unless typed?
        (check-words! (list guard) (list* "get" "set" "sum" kir-word-heads))
        (check-words! cols (list* "get" "set" "sum" kir-word-heads)))
      (append (list (symbol->string tn) guard) cols (list contract effects) out-es slots)))
  (define output (hash-set* (hasheq 'tag (hasheq 'reject reject))
                            'fields (for/list ([o outs]) (hasheq 'name (symbol->string (car o)) 'type (jtype (cdr o))))
                            'reject_values reject-values))
  (define sig (let ([s (hasheq 'state fields 'selector selector 'input inputs
                               'output (for/fold ([h output]) ([k '(fields reject_values)] #:when (zero? (length (let ([v (hash-ref h k)]) (if (hash? v) (hash-keys v) v)))))
                                         (hash-remove h k))
                               'contracts contracts)])
                (if (null? ports) s (hash-set s 'effects (hasheq 'ports ports)))))
  (define types (let loop ([todo used] [acc (hasheq)])
                  (cond [(null? todo) acc]
                        [(hash-ref acc (car todo) #f) (loop (cdr todo) acc)]
                        [else (define u (hash-ref tys (car todo) (lambda () (fail "unknown type ~a" (car todo)))))
                              (define j (match u [(list 'newtype x) (hasheq 'newtype (symbol->string (car todo)) 'of (jtype x))] [_ (jtype u)]))
                              (loop (append (cdr todo) used) (hash-set acc (car todo) j))])))
  (if (zero? (hash-count types))
      (hasheq 'signature sig 'transitions rows)
      (hasheq 'signature sig 'transitions rows 'types types)))

(module+ main
  (require racket/cmdline json)
  (define props? #f)
  (define core? #f)
  (command-line
   #:program "dsl-read"
   #:once-each [("--props") "print the Shen props of the Shen reader" (set! props? #t)]
               [("--core") "print the typed core (G2S-04b)" (set! core? #t)]
   #:args args
   (match (cons props? args)
     [(list #t) (display (sir-props-text (read-table)))]
     [(list #f file) #:when core?
      (define m (dsl-read-file file))
      (for ([v (defn-verdicts m)])
        (printf "DEFN ~a ~a ~a\n" (car v) (cadr v) (if (eq? (cadr v) 'covered) (jsexpr->string (caddr v)) (caddr v))))
      (with-handlers ([exn:fail:dsl-read? (lambda (e) (printf "NO-CORE ~a\n" (exn-message e)) (exit 1))])
        (for ([mc (sir-core-machines (dsl-core m))]) (printf "CORE ~a ~a\n" (car mc) (jsexpr->string (cdr mc)))))]
     [(list #f file)
      (define m (dsl-read-file file))
      (for ([l (sir-module-lines m)]) (printf "SIR ~a\n" l))
      (printf "SIR-END ~a\n" (length (sir-module-lines m)))
      (eprintf "dsl-read: ~a sha256=~a forms=~a\n" file (sir-module-sha256 m) (length (sir-module-lines m)))]
     [_ (eprintf "usage: dsl-read [--core] FILE | --props\n") (exit 2)])))

(module+ test
  (require rackunit racket/runtime-path)
  (define-runtime-path root "../..")
  (define (rd s) (sir-module-lines (dsl-read s)))
  (define (bad? s) (with-handlers ([exn:fail:dsl-read? (lambda (e) #t)]) (dsl-read s) #f))
  ;; R6 canonical printing: flat and/or, nested let, constructors, text, decimal integers
  (check-equal? (rd "(invariant n (claim (and a (and b c) (or d (or e f)))))")
                '("(invariant n (claim (and a b c (or d e f))))"))
  (check-equal? (rd "(op o (body (let x 1 y 2 (add x y)) (default v none) (some 3) \"é x\" -5))")
                '("(op o (body (let x 1 (let y 2 (add x y))) (default v (ctor none)) (ctor some 3) (text 233 32 120) -5))"))
  ;; R1/R2: templates, defined after use, nested, outermost first, rescanned; R3 deviation as written
  (check-equal? (rd "(syntax (t1 G Q) (seq (when G (t2 Q)) (and G x)))
(syntax (t2 Z) (read-one r Z ()))
(op o (body (t1 (or a b) (t2 q))))
(deviation d (of o) (replace (t1 (or a b) q) (t1 true q)))")
                '("(op o (body (seq (when (or a b) (read-one r (read-one r q ()) ())) (and (or a b) x))))"
                  "(deviation d (of o) (replace (t1 (or a b) q) (t1 true q)))"))
  (check-true (bad? "(op o (body (t 1))) (syntax (t A) (x A))"))                     ; use before definition
  (check-true (bad? "(syntax (t A) (x A)) (query q (body (t 1)))"))                  ; use outside an op
  (check-true (bad? "(syntax (t A) (x A)) (op o (t 1 2))"))                         ; arity
  (check-true (bad? "(syntax (t A) (x A)) (syntax (t B) (y B))"))                    ; duplicate
  (check-true (bad? "(syntax (t A) (t A)) (op o (t 1))"))                            ; deeper than 32
  (check-true (bad? "(syntax t (x)) (op o)"))                                        ; malformed
  ;; R4: defn capture (signature, patterns, where guard, two arguments, constructor patterns)
  (check-equal? (rd "(defn f {(option n) --> i64} [none] -> 1 [some M] -> (add M 1))")
                '("(fn f (sig (args (option n)) i64) (clause (pats (ctor none)) 1) (clause (pats (ctor some M)) (add M 1)))"))
  (check-equal? (rd "(defn g {i64 --> i64 --> boolean} X Y -> true where (le X Y) _ _ -> false)")
                '("(fn g (sig (args i64 i64) boolean) (clause (pats X Y) true (where (le X Y))) (clause (pats _ _) false))"))
  (check-equal? (rd "(syntax (t) (x)) (defn h {i64 --> i64} N -> (t))") '("(fn h (sig (args i64) i64) (clause (pats N) (t)))"))
  (check-true (bad? "(defn f {i64 --> i64})"))                                       ; no clause
  (check-true (bad? "(defn f {i64 i64} X -> X)"))                                    ; signature
  (check-true (bad? "(defn f {i64 --> i64} X Y -> X)"))                              ; pattern count
  (check-true (bad? "(defn f i64 X -> X)"))                                          ; no signature
  ;; R5: enum cases as one node, declaration order
  (check-equal? (rd "(type s (enum (storage int) (b 2) (a 1)))") '("(type s (enum (storage int) (cases (b 2) (a 1))))"))
  (check-equal? (rd "(type s (enum x y))") '("(type s (enum (cases x y)))"))
  ;; reading: | and non-top forms and non-admitted numeric tokens are errors; braces spliced
  (check-true (bad? "(op o a | b)"))
  (check-true (bad? "(defn f {i64 --> i64} [| X] -> X)"))
  (check-true (bad? "(defn f {i64 --> i64} [A | X Y] -> X)"))
  (check-equal? (rd "(defn f {i64 --> i64} [A B | X] -> [X | []] [] -> [A [B]])")
                '("(fn f (sig (args i64) i64) (clause (pats (A cons B X)) (X)) (clause (pats ()) (A (B))))"))
  (check-true (bad? "(zork 1)"))
  (check-true (bad? "(op o 1e3)"))
  (check-true (bad? "(op o 9223372036854775807)"))
  (check-true (bad? "(op o \"a c#34; b\")"))
  (check-equal? (rd "\\\\ c\n(op o \"\\\\ not a comment\")") '("(op o (text 92 92 32 110 111 116 32 97 32 99 111 109 109 101 110 116))"))
  ;; G2S-04b typed core: match trees as if chains over words, coverage, cycles, availability
  (define (vs s) (map (lambda (v) (if (eq? (cadr v) 'covered) (cdr v) (list 'rejected))) (defn-verdicts (dsl-read s))))
  (check-equal? (vs "(defn f {(option i64) --> i64} [none] -> 0 [some M] -> (sub M (neg-free)))") '((rejected)))
  (check-equal? (vs "(defn f {(option i64) --> i64} [none] -> -2 [some M] -> (if (lt M 3) M 3))")
                '((covered (("if" ("=" "f:0.tag" 0) ("-" 0 2) ("if" (">" 3 "f:0.1") "f:0.1" 3))))))
  (check-equal? (vs "(defn f {i64 --> boolean} N -> (or (ge N 1) (not (eq N 0))))")
                '((covered (("if" ("<=" 1 "f:0") #t ("if" ("=" "f:0" 0) #f #t))))))
  (check-equal? (vs "(defn f {i64 --> (option i64)} 0 -> [none] N -> [some N])")
                '((covered (("if" ("=" "f:0" 0) 0 1) ("if" ("=" "f:0" 0) 0 "f:0")))))
  (check-equal? (vs "(defn f {i64 --> i64} 0 -> 1)") '((rejected)))                          ; RD-4
  (check-equal? (vs "(defn f {boolean --> i64} true -> 1 false -> 0)") '((covered (("if" "f:0" 1 0)))))
  (check-equal? (vs "(defn f {i64 --> i64} N -> (g N)) (defn g {i64 --> i64} N -> (f N))") '((rejected) (rejected)))  ; RD-5
  (check-equal? (vs "(defn f {i64 --> i64} N -> (mul N 2))") '((rejected)))                  ; banned
  (check-equal? (vs "(defn f {i64 --> i64} N -> (min2 N 2))") '((rejected)))                 ; kir no
  (check-equal? (vs "(defn f {i64 --> i64} n -> 1)") '((rejected)))                          ; a symbol pattern
  (check-equal? (vs "(defn f {i64 --> i64} N -> (g N 1)) (defn g {i64 --> i64} N -> N)") '((rejected) (covered ("g:0"))))  ; arity
  (check-exn #rx"div has no K-IR availability"
             (lambda () (dsl-core (dsl-read "(defn h {i64 --> i64} N -> (div N 2)) (op o (body (let x (h 4))))"))))
  (define mc (dsl-core (dsl-read "(type c (int 8 unsigned (max 9)))
(defn inc {i64 --> i64} N -> (add N 1))
(machine m (state (xs (array c 2) (diag x))) (selector op) (input (k i64)) (reject -1) (contracts (keep 0))
  (transition t (guard (lt (inc k) 2)) (update (xs (put xs k (inc (get xs k))))) (contract keep) (effects begin (commit tx))))")))
  (check-equal? (cdar (sir-core-machines mc))
                (hasheq 'signature (hasheq 'state (list (hasheq 'name "xs" 'len 2 'diag "x" 'type "c")) 'selector (hasheq 'name "op")
                                           'input (list (hasheq 'name "k")) 'output (hasheq 'tag (hasheq 'reject -1)) 'contracts (hasheq 'keep 0))
                        'transitions '(("t" (">" 2 ("+" "k" 1)) ("set" "xs" "k" ("+" ("get" "xs" "k") 1)) "keep" (("begin" "tx") ("commit" "tx"))))
                        'types (hasheq 'c (hasheq 'int (hasheq 'bits 8 'signed #f) 'max 9))))
  (check-exn #rx"unknown clause" (lambda () (dsl-core (dsl-read "(machine m (state) (zork 1))"))))
  ;; G2S-05b: a typed machine's rows are surface forms; a record takes its type from the context
  (define (tm body) (cdar (sir-core-machines (dsl-core (dsl-read (string-append "(type q (int 32 signed (min 0) (max 9)))
(type md (enum (storage string) (a \"A\") (b \"B\")))
(type r (record (m md always) (n q always)))
(machine m (state (xs (array r 2) (diag x))) (selector op) (input (k (int 64 signed (min 0) (max 1)))) (reject -1)
  (outputs (o (option q))) (reject-values) (contracts (keep 0))
  (transition t " body "))"))))))
  (define tm1 (tm "(guard (case (field (get xs k) m) (a true) (else false))) (update (xs (put xs k (record (n 0) (m (enum md b)))))) (contract keep) (out (o (some (get-or none 1))))"))
  (check-equal? (hash-ref tm1 'transitions)
                '(("t" ("case" ("field" ("get" "xs" "k") "m") ("a" #t) ("else" #f)) ("set" "xs" "k" ("record" "r" ("enum" "md" "b") 0))
                       "keep" () ("some" ("get_or" ("none") 1)))))
  (check-equal? (hash-ref (hash-ref tm1 'signature) 'output) (hasheq 'tag (hasheq 'reject -1) 'fields (list (hasheq 'name "o" 'type (hasheq 'option "q")))))
  (check-equal? (hash-ref (hash-ref tm1 'types) 'md) (hasheq 'storage "string" 'enum '(("a" "A") ("b" "B"))))
  (check-exn #rx"needs each field of" (lambda () (tm "(guard true) (update (xs (put xs k (record (n 0))))) (contract keep) (out (o none))")))
  (check-exn #rx"must give every output field" (lambda () (tm "(guard true) (contract keep)")))
  (check-exn #rx"names no port op with request slots" (lambda () (tm "(guard true) (contract keep) (out (o none)) (slots (jobs put none))")))
  (check-exn #rx"unbound name zz" (lambda () (tm "(guard (eq zz 1)) (contract keep) (out (o none))")))
  (check-exn #rx"malformed machine" (lambda () (dsl-core (dsl-read "(machine m (state (xs (array i64 1) (diag x))) (selector s) (reject -1) (contracts) (transition t (guard)))"))))
  (check-equal? (vs "(type w (int 64 signed)) (defn f {i64 --> boolean} N -> (k.fits? N w))")
                '((covered (("and" ("<=" ("-" ("-" 0 9223372036854775807) 1) "f:0") ("<=" "f:0" 9223372036854775807))))))
  (check-equal? (vs "(defn f {i64 --> i64} N -> (add N (i64 \"#x10\")))") '((rejected)))
  (check-equal? (vs "(defn f {i64 --> i64} N -> (add N (i64 \"+5\")))") '((rejected)))
  (check-equal? (vs "(type t (text (len 9 char) utf8mb4 utf8mb4_bin)) (defn f {(option t) --> t} [some X] -> X [none] -> X)") '((rejected)))
  (check-equal? (vs "(type t (text (len 9 char) utf8mb4 utf8mb4_bin)) (defn f {(option t) --> i64} [some X] -> (g X) [none] -> 0) (defn g {i64 --> i64} N -> N)") '((rejected) (covered ("g:0"))))
  ;; the source hash
  (check-equal? (sir-module-sha256 (dsl-read "(op o)")) (bytes->hex-string (sha256-bytes #"(op o)")))
  ;; the shipped modules read, deterministically; no template use survives outside deviations
  (for ([p (list (build-path root "specs" "c7-shaped.g2s.shen") (build-path root "lang" "shen" "kx" "doc" "c5-list.g2s.shen"))])
    (define m1 (dsl-read-file p))
    (check-equal? (sir-module-lines m1) (sir-module-lines (dsl-read-file p)))
    (check-equal? (sir-module-sha256 m1) (bytes->hex-string (sha256-bytes (file->bytes p)))))
  (define c7 (dsl-read-file (build-path root "specs" "c7-shaped.g2s.shen")))
  (for ([l (sir-module-lines c7)] #:unless (regexp-match? #rx"^[(]deviation " l))
    (check-false (regexp-match? #rx"[(]c7-(numbering|webhook-scan|webhook-dispatch) " l) l))
  (check-true (for/or ([l (sir-module-lines c7)]) (regexp-match? #rx"^[(]fn next-seq [(]sig [(]args [(]option seq-num[)][)] i64[)]" l)))
  (check-true (regexp-match? #rx"g2s.sir-tops \\[spec-module " (sir-props-text (read-table)))))
