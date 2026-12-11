#lang racket/base
;; dsl-read: the Racket reader of a `g2s 1` module, bytes -> S-IR (G2S-04a; G2S-DESIGN §0.3, §2.1-2.3,
;; §2.6; G2S-DAG row G2S-04a). tcb-report class: checked (R-TCB, ratified 2026-12-08: a `checked`
;; member may carry meaning). Differential: G-READ, compiler/lang/g2s-kx.rkt --suite gread (the Shen
;; reader lang/shen/kernel/sir.shen must print byte-identical S-IR for every synthetic module).
;; Mutants: checks/mutants/RD-1.patch (an `and` conjunct dropped), RD-3.patch (a defn's first two
;; clauses swapped), RD-7.patch (this printer nests a 3-conjunct `and`).
;; S-IR -> typed core (match trees -> if chains, coverage, the per-IR availability check) is G2S-04b.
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
(require racket/list racket/string racket/match racket/file file/sha1 "g2s-table.rkt" "g2s-lint.rkt")
(provide (struct-out sir-module) (struct-out exn:fail:dsl-read)
         dsl-read dsl-read-file sir->string sir-props-text top-heads)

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

(module+ main
  (require racket/cmdline)
  (define props? #f)
  (command-line
   #:program "dsl-read"
   #:once-each [("--props") "print the Shen props of the Shen reader" (set! props? #t)]
   #:args args
   (match (cons props? args)
     [(list #t) (display (sir-props-text (read-table)))]
     [(list #f file)
      (define m (dsl-read-file file))
      (for ([l (sir-module-lines m)]) (printf "SIR ~a\n" l))
      (printf "SIR-END ~a\n" (length (sir-module-lines m)))
      (eprintf "dsl-read: ~a sha256=~a forms=~a\n" file (sir-module-sha256 m) (length (sir-module-lines m)))]
     [_ (eprintf "usage: dsl-read FILE | --props\n") (exit 2)])))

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
