#lang racket/base
;; G2S lint (G2S-02; G2S-DESIGN §1.2, DSL-KERNEL K0/K5/K13, Rev1 C6/C14).
;; tcb-report class: support. It runs on the bytes of a `*.g2s.shen` module, before Shen reads
;; it, so no Shen reader hazard can bypass it. It is feedback for authors, never evidence:
;; dsl-read (G2S-04a/b) and the Racket judgments decide. It never calls Racket `read`.
;; G2S-04a: dsl-read.rkt reads module bytes with tokenize+parse below (any tokenizer finding is a
;; read error there), so the tokenizer is on the meaning path; that use is covered by G-READ
;; (g2s-kx.rkt --suite gread: the Shen reader must read the same tree). The findings stay feedback.
;;
;;   racket compiler/lang/g2s-lint.rkt [--import FILE]... FILE...
;;     prints one line per finding; exit 1 when any file has a finding.
;;     --import FILE adds the defn/qfn/formatter/query/syntax names FILE declares (an imported
;;     module) to the callable names; the import is not hash-checked here (dsl-read does that).
;;
;; Findings (code: rule; source):
;;   numeric-token  a token Shen reads as a number other than -?[0-9]+ (1e3 .5 +5 1.0); K0, C14
;;   int-bound      an integer token beyond +-(2^61-1), anywhere (defn bodies included); K0, §1.2
;;   string-escape  c# inside a string literal; K0, C14
;;   lexical        unterminated string/comment, unbalanced brackets, invalid UTF-8, U+0000;
;;                  and the reader-fidelity rules below (Shen 43.7 reader.shen)
;;   name-dunder    a name containing __ (L§0; row lexical:name)
;;   bracket        [ ] { } | outside a defn, or { } / | misplaced inside one; K0, K13 #5
;;   banned-head    a Shen form head anywhere (K13 #1-3, §1.2 list) or a canonical-sir not-head
;;   raw-arith      + - * / heading a list; K13 #4
;;   not-top        a top-level form whose head is no `top` row of the construct table
;;   language       (language ...) differs from the table's (language g2s 1); K1
;;   bad-clause     a clause of a clause form that is no row with that ctx (grammar-directed)
;;   unknown-head   a list in a call position whose head is no table row, no declared or
;;                  imported callable and no syntax parameter (§1.2 first bullet)
;;   defn-signature a defn without exactly one {...} signature, as its third element
;;   defn-ctor      a [...] term inside a defn whose head is not a constructor row; K5
;;   defn-operator  a defn body head without K-IR availability, or in banned-in-defn (DV-1); K5
;;   defn-recursion a defn that refers to itself; defn-cycle: a cycle among defns; K13 #3
;;   draft-gate     a PROPOSED construct in a module not marked (draft) (CV-2;
;;                  g2s-table.rkt draft-gate-violations)
;;   lab-ref        a string or symbol naming a `.lab.shen` file (K0, K13 #15). The design fixes
;;                  no reference syntax, so the rule is the narrowest grounded one: any token
;;                  containing ".lab.shen".
;; Grammar: top-level heads, clause legality (the ctx column) and the call-position vocabulary
;; all come from lang/g2s-constructs.rktd. Binding positions such as `(project_id project-id
;; (in path))` are recognised by the small form map below (each key is a table row, tested), so
;; a binder name is never taken for a call. The Shen denylist is K13/§1.2 text, deliberately
;; not a table section (G2S-01 RECORD, decision 4).
;; Reader fidelity (pinned kernel 43.7, sources/reader.shen): the token boundaries are Shen's, so
;; the tree linted is the tree Shen reads. whitespace? is {9 10 13 32} (FF, VT, NBSP are not
;; whitespace); a \\ comment ends at the first return? byte {9 10 13}; ; : , are tokens of their
;; own and are reported lexical (the grammar never needs them; K0); a symbol byte is
;; [a-zA-Z0-9] or misc? (reader.shen:300-302), any other byte outside a string or comment is
;; lexical (Shen cannot read it); <> (read as [vector 0]) is lexical; ($ X) (spliced by
;; add-sexpr) is a banned head; U+0000 is lexical anywhere (read-loop drops byte 0); a \* or \\
;; inside a \* comment is lexical (Shen nests comments there).
(require racket/list racket/string racket/file "g2s-table.rkt")
(provide (struct-out diag) lint-text lint-file module-callables shen-denylist
         clause-forms binder-heads
         ;; G2S-04a: dsl-read.rkt reads with this tokenizer, so both use Shen's token boundaries
         tokenize+parse)

(struct diag (code line msg) #:transparent)

;; K13 #1-#3 and G2S-DESIGN §1.2 (raw arithmetic is reported as raw-arith).
(define shen-denylist
  '(datatype defmacro defprolog defcc package define declare tc eval eval-kl set value load
    read-file write-to-file open pr output error simple-error trap-error freeze thaw gensym
    get-time random preclude include synonyms cases cond do $))
(define raw-arith '(+ - * /))
(define shen-ws '(#\space #\tab #\newline #\return))
(define comment-end '(#\newline #\tab #\return))
(define shen-punct '(#\; #\: #\,))
(define shen-misc (string->list "=-*/+_?$!@~.><&%'#`"))
(define (sym-char? c)
  (or (char<=? #\a c #\z) (char<=? #\A c #\Z) (char<=? #\0 c #\9) (memv c shen-misc)))

;; Clause forms: every list child after the positional slots must be a row whose ctx is the
;; form's ctx (spec-module clauses use ctx `module`). (head ctx positional-slots)
(define clause-forms
  '((spec-module module 1) (database database 1) (table table 1) (port port 1)
    (http-error http-error 1) (env-outcome env-outcome 1) (lock-decl lock-decl 1)
    (query query 1) (op op 1) (machine machine 1) (invariant invariant 1) (lemma lemma 1)
    (legacy-hole legacy-hole 1) (deviation deviation 1) (legacy-snapshot legacy-snapshot 2)
    (asis-equiv asis-equiv 1) (pipeline pipeline 0) (transition transition 1)))
;; Clause forms nested inside a clause form: (parent clause).
(define nested-clause-forms '((op pipeline) (machine transition)))
;; Clauses whose arguments are call positions: (form-head . clause-heads).
(define call-clauses
  '((op body) (query body) (invariant assume claim expect) (transition guard update)
    (deviation replace)))
;; Call-position forms with binding children. Each key is a table row head (tested):
;;   record values aggs serialize headers keys update assign touch: every list child is (name e ...)
;;     (update is K10's (update (field e)); assign and touch are the K8 DML column writes)
;;   select: child 1 is a relation, the rest are (name e)        (K8)
;;   fail: children after the error name are (name e)             (K9; http-error args)
;;   read-one read-page: child 3 is the argument tuple            (K9)
;;   on: child 1 is the (sql-err s) pattern                       (K8 DML)
;;   case: child 1 is the scrutinee, the rest are arms (tag e ...) (K7/K9; L§1: every tag or an else)
;;   unique: (group c) (key k) (where p)                          (K11 claim language)
(define binder-heads '(record values aggs serialize headers keys update assign touch))
(define unique-clauses '(group key where))

(define (lint-text text #:table [t (read-table)] #:callables [extra '()])
  (define out '())
  (define (bad code line fmt . args) (set! out (cons (diag code line (apply format fmt args)) out)))
  (define nodes (tokenize+parse text bad (car (kernel-ref t 'lint-bound))))
  (when nodes (lint-tree nodes t extra bad))
  (sort (reverse out) < #:key diag-line))

(define (lint-file path #:table [t (read-table)] #:imports [imports '()])
  (define extra (append-map (lambda (p) (module-callables (file->string p) t)) imports))
  (lint-text (file->string path) #:table t #:callables extra))

;; ---------------------------------------------------------------- bytes -> tree
;; node: (vector kind line payload); kind paren|bracket|brace -> list of nodes; sym|int|str|bar.
(define (tokenize+parse text bad bound)
  (define n (string-length text))
  (define line 1)
  (define (peek i) (if (< i n) (string-ref text i) #\nul))
  (define toks '())
  (define (emit! k v) (set! toks (cons (vector k line v) toks)))
  (when (regexp-match? #rx"\uFFFD" text) (bad 'lexical 1 "invalid UTF-8 (or U+FFFD) in the module"))
  (when (regexp-match? #rx"\u0000" text) (bad 'lexical 1 "U+0000 in the module (Shen's read-loop drops it)"))
  (let loop ([i 0])
    (when (< i n)
      (define c (string-ref text i))
      (cond
        [(char=? c #\newline) (set! line (add1 line)) (loop (add1 i))]
        [(memv c shen-ws) (loop (add1 i))]
        [(and (char=? c #\\) (char=? (peek (add1 i)) #\\))
         (let skip ([j i]) (if (or (>= j n) (memv (string-ref text j) comment-end)) (loop j) (skip (add1 j))))]
        [(and (char=? c #\\) (char=? (peek (add1 i)) #\*))
         (define start line)
         (let skip ([j (+ i 2)])
           (cond [(>= j n) (bad 'lexical start "unterminated \\* comment")]
                 [(and (char=? (string-ref text j) #\*) (char=? (peek (add1 j)) #\\)) (loop (+ j 2))]
                 [(and (char=? (string-ref text j) #\\) (memv (peek (add1 j)) '(#\* #\\)))
                  (bad 'lexical line "\\~a inside a \\* comment (Shen nests comments)" (peek (add1 j)))
                  (skip (+ j 2))]
                 [else (when (char=? (string-ref text j) #\newline) (set! line (add1 line)))
                       (skip (add1 j))]))]
        [(char=? c #\")
         (define start line)
         (let scan ([j (add1 i)])
           (cond [(>= j n) (bad 'lexical start "unterminated string")]
                 [(char=? (string-ref text j) #\")
                  (define s (substring text (add1 i) j))
                  (when (regexp-match? #rx"c#" s) (bad 'string-escape start "c# inside a string literal (K0)"))
                  (set! line start) (emit! 'str s)
                  (set! line (+ start (length (regexp-match* #rx"\n" s))))
                  (loop (add1 j))]
                 [else (scan (add1 j))]))]
        [(memv c '(#\( #\) #\[ #\] #\{ #\} #\|)) (emit! 'delim c) (loop (add1 i))]
        [(memv c shen-punct) (bad 'lexical line "~a is a Shen reader token; not admitted (K0)" c) (loop (add1 i))]
        [(not (sym-char? c)) (bad 'lexical line "~s is no Shen symbol byte (reader.shen alpha?)" c) (loop (add1 i))]
        [else
         (define j (let scan ([j i]) (if (or (>= j n) (not (sym-char? (string-ref text j)))) j (scan (add1 j)))))
         (emit! 'atom (substring text i j))
         (loop j)])))
  (define (atom-node tok)
    (define s (vector-ref tok 2))
    (define l (vector-ref tok 1))
    (cond
      [(regexp-match? #px"^[+-]*\\.?[0-9]" s)
       (cond [(not (regexp-match? #px"^-?[0-9]+$" s))
              (bad 'numeric-token l "numeric token ~a: only -?[0-9]+ is admitted; use (i64 \"...\") or (dec \"...\")" s)
              (vector 'sym l (string->symbol s))]
             [else (define v (string->number s))
                   (when (> (abs v) bound)
                     (bad 'int-bound l "integer ~a beyond +-(2^61-1); write (i64 \"~a\")" s s))
                   (vector 'int l v)])]
      [else (when (equal? s "<>") (bad 'lexical l "<> reads as [vector 0] in Shen; not admitted"))
            (when (regexp-match? #rx"__" s) (bad 'name-dunder l "name ~a contains __ (L§0)" s))
            (when (regexp-match? #rx"[.]lab[.]shen" s) (bad 'lab-ref l "reference to a lab file: ~a" s))
            (vector 'sym l (string->symbol s))]))
  (define closer #hash((#\( . #\)) (#\[ . #\]) (#\{ . #\})))
  (define kind-of #hash((#\( . paren) (#\[ . bracket) (#\{ . brace)))
  ;; top level: the node list; nested: (cons rest-tokens nodes); #f on a structural error
  (let parse ([ts (reverse toks)] [want #f] [acc '()] [open-line 0])
    (cond
      [(null? ts) (if want (begin (bad 'lexical open-line "unclosed ~a" want) #f) (reverse acc))]
      [else
       (define tok (car ts))
       (define k (vector-ref tok 0))
       (define v (vector-ref tok 2))
       (cond
         [(eq? k 'str)
          (when (regexp-match? #rx"[.]lab[.]shen" v) (bad 'lab-ref (vector-ref tok 1) "reference to a lab file: ~s" v))
          (parse (cdr ts) want (cons (vector 'str (vector-ref tok 1) v) acc) open-line)]
         [(eq? k 'atom) (parse (cdr ts) want (cons (atom-node tok) acc) open-line)]
         [(eqv? v #\|) (parse (cdr ts) want (cons (vector 'bar (vector-ref tok 1) '\|) acc) open-line)]
         [(hash-ref closer v #f)
          => (lambda (cl)
               (define sub (parse (cdr ts) cl '() (vector-ref tok 1)))
               (and sub
                    (parse (car sub) want
                           (cons (vector (hash-ref kind-of v) (vector-ref tok 1) (cdr sub)) acc) open-line)))]
         [(eqv? v want) (cons (cdr ts) (reverse acc))]
         [else (bad 'lexical (vector-ref tok 1) "unbalanced ~a" v) #f])])))

(define (kind x) (vector-ref x 0))
(define (nline x) (vector-ref x 1))
(define (kids x) (vector-ref x 2))
(define (list-node? x) (memq (kind x) '(paren bracket brace)))
(define (sym-of x) (and (eq? (kind x) 'sym) (vector-ref x 2)))
(define (head x) (and (memq (kind x) '(paren bracket)) (pair? (kids x)) (sym-of (car (kids x)))))
(define (node->datum x)
  (case (kind x)
    [(paren bracket brace) (map node->datum (kids x))]
    [else (vector-ref x 2)]))

;; Names a module declares as callable (defn qfn formatter query syntax).
(define (nodes-callables nodes)
  (filter values
          (for/list ([f nodes])
            (define ks (if (list-node? f) (kids f) '()))
            (case (head f)
              [(defn qfn formatter query) (and (>= (length ks) 2) (sym-of (cadr ks)))]
              [(syntax) (and (>= (length ks) 2) (head (cadr ks)))]
              [else #f]))))
(define (module-callables text [t (read-table)])
  (nodes-callables (or (tokenize+parse text void (car (kernel-ref t 'lint-bound))) '())))

;; ---------------------------------------------------------------- tree checks
(define (lint-tree nodes t extra bad)
  (define rows (table-rows t))
  (define vocab (for/hasheq ([r rows] #:unless (eq? (row-head r) '-)) (values (row-head r) #t)))
  (define top-heads (for/list ([r rows] #:when (eq? (row-ctx r) 'top)) (row-head r)))
  (define (clause-ok? ctx h) (for/or ([r rows]) (and (eq? (row-ctx r) ctx) (eq? (row-head r) h))))
  (define ctors (map row-head (filter row-ctor? rows)))
  (define not-heads (cdr (assq 'not-heads (table-canonical t))))
  (define callables (append extra (nodes-callables nodes)))
  (define defn-forms (filter (lambda (f) (eq? (head f) 'defn)) nodes))
  (define defn-names (filter values (map (lambda (f) (and (>= (length (kids f)) 2) (sym-of (cadr (kids f))))) defn-forms)))

  ;; banned heads and bracket placement, over the whole tree. Only a top-level defn opens the
  ;; defn syntax; a defn below the top level is not-top (else it would hide [ ] and DV-1).
  (let walk ([x nodes] [in-defn #f] [top? #t])
    (for ([n x])
      (define h (head n))
      (when h
        (cond [(memq h raw-arith) (bad 'raw-arith (nline n) "raw arithmetic (~a ...): use add/sub (K13 #4)" h)]
              [(or (memq h shen-denylist) (memq h not-heads))
               (bad 'banned-head (nline n) "banned head (~a ...) (K13; G2S-DESIGN §1.2)" h)]
              [(and (eq? h 'defn) (not top?))
               (bad 'not-top (nline n) "defn below the top level: a defn is a top-level form (K5)")]))
      (case (kind n)
        [(bar) (unless in-defn (bad 'bracket (nline n) "| outside a defn"))]
        [(bracket brace) (unless in-defn (bad 'bracket (nline n) "~a outside a defn (K13 #5)"
                                              (if (eq? (kind n) 'brace) "{...}" "[...]")))])
      (when (list-node? n) (walk (kids n) (or in-defn (and top? (eq? h 'defn))) #f))))

  (define (clause-walk f)
    (define spec (assq (head f) clause-forms))
    (when spec
      (define ctx (cadr spec))
      (define calls (cond [(assq (head f) call-clauses) => cdr] [else '()]))
      (for ([c (drop (kids f) (min (length (kids f)) (add1 (caddr spec))))] #:when (list-node? c))
        (define ch (head c))
        (cond
          [(not (and ch (clause-ok? ctx ch)))
           (unless (and ch (or (memq ch shen-denylist) (memq ch raw-arith)))
             (bad 'bad-clause (nline c) "(~a ...) is not a clause of ~a (no row ~a:~a)" ch (head f) ctx ch))]
          [(and (memq ch calls) (memq ch binder-heads))
           (for ([b (cdr (kids c))] #:when (list-node? b)) (for ([a (cdr (kids b))]) (call-walk a '() c)))]
          [(memq ch calls) (for ([a (cdr (kids c))]) (call-walk a '() c))]
          [(and (eq? (head f) 'op) (eq? ch 'input)) (input-walk c)]
          [(member (list (head f) ch) nested-clause-forms) (clause-walk c)]))))

  ;; (input (name TYPE clause ...) ...): clauses are rows with ctx input (in decode on-bad).
  (define (input-walk c)
    (for ([b (cdr (kids c))] #:when (list-node? b))
      (for ([cl (if (>= (length (kids b)) 2) (cddr (kids b)) '())] #:when (list-node? cl))
        (unless (and (head cl) (clause-ok? 'input (head cl)))
          (bad 'bad-clause (nline cl) "(~a ...) is not an input clause (in decode on-bad)" (head cl))))))

  (define (known? h locals) (or (hash-ref vocab h #f) (memq h callables) (memq h locals)))
  (define (call-walk x locals parent)
    (when (eq? (kind x) 'paren)
      (define h (head x))
      (define ks (cdr (kids x)))
      (define (each xs) (for ([a xs]) (call-walk a locals x)))
      (define (bindings xs) (for ([b xs] #:when (list-node? b)) (each (cdr (kids b)))))
      (cond
        [(not h) (each (kids x))]
        [(or (memq h shen-denylist) (memq h raw-arith) (memq h not-heads)) (each ks)]
        [(not (known? h locals))
         (bad 'unknown-head (nline x) "unknown head (~a ...): no construct-table row, declared or imported callable" h)
         (each ks)]
        [(memq h binder-heads) (bindings ks)]
        [(eq? h 'select) (unless (null? ks) (call-walk (car ks) locals x) (bindings (cdr ks)))]
        [(eq? h 'fail) (unless (null? ks) (each (list (car ks))) (bindings (cdr ks)))]
        [(eq? h 'on) (unless (null? ks) (each (cdr ks)))]
        ;; case (K7/K9, L§1): child 1 is the scrutinee, the rest are arms (tag e ...) or (else e ...)
        [(eq? h 'case) (unless (null? ks) (call-walk (car ks) locals x) (bindings (cdr ks)))]
        [(memq h '(read-one read-page))
         (for ([a ks] [i (in-naturals 1)])
           (if (and (= i 3) (list-node? a)) (each (kids a)) (call-walk a locals x)))]
        [(eq? h 'unique)
         (for ([a ks])
           (if (and (list-node? a) (memq (head a) unique-clauses)) (each (cdr (kids a))) (call-walk a locals x)))]
        [else (each ks)])))

  ;; top level, clause forms, call positions
  (for ([f nodes])
    (define h (head f))
    (cond
      [(not (and (eq? (kind f) 'paren) h (memq h top-heads)))
       (bad 'not-top (nline f) "top-level form (~a ...) is not a construct-table top form" (or h (kind f)))]
      [(eq? h 'defn) (lint-defn f t defn-names ctors bad)]
      [else
       (when (eq? h 'spec-module)
         (for ([c (kids f)] #:when (eq? (head c) 'language))
           (unless (equal? (node->datum c) (cons 'language (table-language t)))
             (bad 'language (nline c) "~a: the construct table is (language ~a)" (node->datum c)
                  (string-join (map (lambda (x) (format "~s" x)) (table-language t)) " ")))))
       (define ks (kids f))
       (case h
         [(qfn) (when (>= (length ks) 4) (for ([b (drop ks 3)]) (call-walk b '() f)))]
         [(formatter) (when (>= (length ks) 5) (for ([b (drop ks 4)]) (call-walk b '() f)))]
         [(syntax) (when (>= (length ks) 3)
                     (define params (if (list-node? (cadr ks)) (filter values (map sym-of (cdr (kids (cadr ks))))) '()))
                     (for ([b (drop ks 2)]) (call-walk b params f)))]
         [else (clause-walk f)])]))

  ;; defn call graph: recursion and cycles
  (define edges
    (for/hash ([f defn-forms] #:when (memq (and (>= (length (kids f)) 2) (sym-of (cadr (kids f)))) defn-names))
      (define name (sym-of (cadr (kids f))))
      (values name (remove-duplicates
                    (let syms ([x (cddr (kids f))])
                      (append* (for/list ([n x])
                                 (cond [(list-node? n) (syms (kids n))]
                                       [(and (sym-of n) (memq (sym-of n) defn-names)) (list (sym-of n))]
                                       [else '()]))))))))
  (for ([(d succ) edges])
    (define line (nline (findf (lambda (f) (and (>= (length (kids f)) 2) (eq? (sym-of (cadr (kids f))) d))) defn-forms)))
    (cond
      [(memq d succ) (bad 'defn-recursion line "defn ~a refers to itself (no recursion; K13 #3)" d)]
      [(let reach ([todo succ] [seen '()])
         (cond [(null? todo) #f]
               [(eq? (car todo) d) #t]
               [(memq (car todo) seen) (reach (cdr todo) seen)]
               [else (reach (append (cdr todo) (hash-ref edges (car todo) '())) (cons (car todo) seen))]))
       (bad 'defn-cycle line "defn ~a is on a defn call cycle (K13 #3)" d)]))

  ;; CV-2
  (define (line-of h)
    (let find ([x nodes])
      (for/or ([n x]) (or (and (eq? (head n) h) (nline n)) (and (list-node? n) (find (kids n)))))))
  (for ([h (draft-gate-violations t (map node->datum nodes))])
    (bad 'draft-gate (or (line-of h) 0) "PROPOSED construct ~a in a module not marked (draft) (CV-2)" h)))

;; (defn NAME {SIG} clause-tokens ...): the body language is K-IR plus if (K5; DV-1).
(define (lint-defn f t defn-names ctors bad)
  (define ks (kids f))
  (define name (and (>= (length ks) 2) (sym-of (cadr ks))))
  (define braces (let count ([x ks]) (for/sum ([n x]) (+ (if (eq? (kind n) 'brace) 1 0)
                                                          (if (list-node? n) (count (kids n)) 0)))))
  (unless (and name (>= (length ks) 3) (eq? (kind (caddr ks)) 'brace) (= braces 1))
    (bad 'defn-signature (nline f) "defn ~a: exactly one {...} signature, right after the name" (or name '?)))
  (when (and (>= (length ks) 3) (eq? (kind (caddr ks)) 'brace))
    (let sig ([x (kids (caddr ks))])
      (for ([n x])
        (when (memq (kind n) '(bracket bar)) (bad 'bracket (nline n) "defn ~a: [ or | inside the signature" name))
        (when (list-node? n) (sig (kids n))))))
  (let body ([x (if (>= (length ks) 3) (cdddr ks) '())] [in-bracket #f])
    (for ([n x])
      (case (kind n)
        [(bar) (unless in-bracket (bad 'bracket (nline n) "defn ~a: | outside a constructor term" name))]
        [(bracket)
         (unless (memq (head n) ctors)
           (bad 'defn-ctor (nline n) "defn ~a: [~a ...] is not a constructor term (constructors: ~a)" name
                (head n) ctors))
         (body (kids n) #t)]
        [(paren)
         (define h (head n))
         (cond [(and h (memq h (table-banned t)))
                (bad 'defn-operator (nline n) "defn ~a: ~a is banned in a defn body (DV-1; K5)" name h)]
               [(not (and h (or (defn-admissible? t h) (memq h defn-names) (memq h ctors))))
                (unless (and h (or (memq h shen-denylist) (memq h raw-arith)))
                  (bad 'defn-operator (nline n) "defn ~a: (~a ...) has no K-IR availability (K5; G2S-DESIGN §1.5)" name h))])
         (body (kids n) in-bracket)]))))

;; Test data. Each fixture line is indented two spaces inside its here-string (so tcb-report's
;; column-0 form scan never mistakes fixture text for module code) and dedented on use.
(module+ test
  (define (dedent s)
    (string-join (for/list ([l (string-split s "\n" #:trim? #f)])
                   (if (string-prefix? l "  ") (substring l 2) l))
                 "\n"))
  (define corpus (dedent #<<END-OF-CORPUS
  (spec-module corpus (language g2s 1) (imports (v3-common (sha256 "0000000000000000000000000000000000000000000000000000000000000000"))))
  \\ K2-K4: types, wire, codec, configuration, schema, session, tables, legacy rows
  (type seq-num (int 32 signed))
  (type issue-id (newtype (int 32 signed (min 1))))
  (type flag01 (bool tinyint01 (wire json-bool)))
  (type row-state (enum (storage int) (active 1) (inactive 0) (deleted -1) (procore-user -6)))
  (type text10 (text (len 10 char) utf8mb4 utf8mb4_0900_ai_ci))
  (type money (decimal 12 2 (wire decimal-number)))
  (type issue-row (record (id issue-id always) (name (option text10) nullable)))
  (wire-format f1-ymd f2-iso-zulu (f7-project-tz tbd))
  (codec-rule empty-to-null trim floor (clamp 0 10) (max-len 255) (default 1))
  (config changelog-enabled bool)
  (database tenant (schema "inventory/schema.json" (sha256 "00")))
  (session s0 (server "8.0.46") (charset utf8mb4) (collation utf8mb4_0900_ai_ci) (sql-mode strict)
    (time-zone "+00:00") (isolation repeatable-read) (max-execution-time 0) (prepares emulated) (status assumed))
  (table issue (db tenant) (refine (state row-state (legacy lr-11)) (seq_num seq-num)) (context (project-key project_id)))
  (tenant-param has-issue-name-unique bool (probe (index-exists tenant issue issue_project_name_unique)))
  (legacy lr-11 issue (in state (lits 1 0 -1 -2 -3 -4 -6)) refuse (why "State.php:16-22"))
  \\ K6: ports, errors, outcomes, locks
  (port issue-events (kind enqueue) (sync async)
    (op created (in (record (issue-id issue-id))) (out unit))
    (phase post-commit) (legacy-phase in-tx) (failure swallow) (requires-sweeper true)
    (idempotency none) (dry-run suppress) (scope-key (tenant project)) (delivery best-effort)
    (domain (issue-id 1 2)) (model scripted-fanout) (crash-points (enqueue-before-commit)) (verify forall-valuations))
  (envelope busy-body (record (code text10 always) (message text10 always)))
  (http-error lock-busy (status 422) (envelope busy-body) (body (code "busy") (message "x")) (headers))
  (http-error server-error (status 500) (envelope busy-body) (body (code "server") (message "x")) (headers))
  (sql-errors db-rejected (too-long bad-string not-null out-of-range bad-date dup-key fk-missing bad-param))
  (env-outcome deadlock (post-state tx-rolled-back) (map write-conflict))
  (env-outcome wh-swallowed-deadlock (post-state tx-lost (continue autocommit)) (map no-active-transaction))
  (lock-decl seq-lock (template "fg:issue-seq:~a" project-id) (timeout-s 30) (scope server)
    (lifetime outermost-tx) (reentrant counted) (sqlite unsupported))
  \\ K5: defn (brackets, the one signature, where guards, 2^61-1 and its negation), qfn, formatter, syntax
  (defn next-number
    {seq-num --> (option seq-num)}
    N -> [some (add N 1)] where (k.fits? (add N 1) seq-num)
    _ -> [none])
  (defn status-or-default
    {(option seq-num) --> seq-num}
    [some S] -> S
    [none]   -> (next-edge 1))
  (defn next-edge {i64 --> i64} X -> (if (and (le X 2305843009213693951) (gt X -2305843009213693951)) (sub X 1) X))
  (qfn visible ((r issue) (actor user-id) (show bool))
    (or show (or (> r.status 0) (and (= r.status 0) (= r.reported_by actor)))))
  (formatter issue-name ((code text10) (seq i64)) text10
    (concat code "-" (pad-left-nontrunc (to-text seq) 3 "0")) (max-chars 31))
  \\ K8: queries
  (query q-max (db tenant) (params (p project-id) (actor user-id) (show bool))
    (body (group (where (from issue i) (and (= i.project_id p) (= i.state (enum row-state active)) (visible i actor show)))
                 (keys) (aggs (m (max i.seq_num)))))
    (result (record (m (option seq-num) nullable))) (cardinality one))
  (query q-subs (db tenant) (params (p project-id))
    (body (select (where (from webhook_subscriptions s) (and (= s.project_id p) (not-null s.url))) (id s.id) (url s.url)))
    (result (record (id i64 always) (url text10 always))) (cardinality many))
  (syntax (numbering Gate MaxQ)
    (seq (when Gate (lock got seq-lock project_id) (unless (some-is got 1) (fail lock-busy)))
         (read-one ms MaxQ (project_id actor show) (or (fail server-error)))
         (let seq (next-number ms.m))))
  \\ K9: an op, CR-11b pipeline order, binding positions, explicit webhook statements in the tx (OPEN 7)
  (op c-create
    (route post "/api/v3/project/{project_id}/issues" (constraint project_id "[0-9]+"))
    (pipeline (authenticate public-api (on-fail unauthorized))
              (permission project_id (on-missing not-found-mw) (on-forbidden forbidden-project) (via access-cache))
              (dry-run (header "X-FG-Dry-Run") (outer-tx))
              (rate-limit oauth-client (on-deny rate-limited))
              (scope "issues:write" (on-fail insufficient-scope))
              (audit api-write))
    (input (project_id project-id (in path))
           (description text10 (in body) (decode trim empty-to-null (max-len 10)))
           (status (option text10) (in body) (decode php-empty-to-null)))
    (body
      (let actor 6)
      (let budget (dec "12.50"))
      (let big (i64 "9223372036854775807"))
      (let-port show access has-permission (record (user actor) (perm issue-show-draft)))
      (let-port fa flags enabled (record (key "multi-equipment-issues") (project (some project_id))))
      (tx (on-env deadlock) (on-env lock-wait-timeout)
        (numbering fa q-max)
        (insert ins issue (values (project_id project_id) (seq_num seq) (state (enum row-state active))
                                  (description description) (name (some (issue-name "GI" seq))))
          (on (sql-err s) (fail db-rejected (cause s))))
        (swallow (as wh-subs) (catches throwable) (default subs none)
          (read-page subs q-subs (project_id)))
        (swallow (as wh-insert) (catches sql) (default whe none)
          (insert whe webhook_events (values (issue_id ins.last-id) (status "held"))))
        (swallow (as wh-orphan) (catches throwable)
          (update-present upd webhook_subscriptions (values (status "disabled"))))
        (emit issue-events created (record (issue-id ins.last-id)) (phase legacy-in-tx)))
      (respond 201 (record (id ins.last-id) (when-ok (if (true? (= actor 6)) 1 0)))
               (serialize (reported_on f1-ymd) (created_at f2-iso-zulu)))))
  (legacy-snapshot c-create dry-run (why "C4"))
  \\ K10: a machine (put/get; update bindings)
  (machine ledger
    (state (balances (array cell 4)))
    (selector selector) (input (amount cell) (to acct-idx))
    (transition deposit (guard (le amount 100))
      (update (balances (put balances to (add (get balances to) amount))))
      (effects begin journal-append commit)))
  \\ K11: holes, deviations with requires, invariants, lemma, equivalence, fixtures, scenarios
  (legacy-hole lh-x (ticket tbd) (bugs-md "BUGS.md:1") (summary "x"))
  (deviation dev-4224 (of c-create) (status approved) (owner fg-f4)
    (replace (numbering fa q-max) (numbering true q-max)) (why "x"))
  (deviation dev-wh-deadlock (of c-create) (status approved) (owner fg-f4) (requires dev-4224)
    (replace (swallow (as wh-orphan) (catches throwable) (update-present upd webhook_subscriptions (values (status "disabled"))))
             (update-present upd webhook_subscriptions (values (status "disabled"))))
    (why "ticket 4290"))
  (invariant n1 (about (op c-create)) (shape step) (relies lr-11)
    (assume (responds 201))
    (claim (forall-row r issue pre (implies (and (= r.project_id project_id) (true? (visible r actor show)))
                                            (gt seq r.seq_num))))
    (expect pass))
  (invariant n3 (about (op c-create (deviation dev-wh-deadlock))) (shape inductive)
    (claim (unique issue (group project_id) (key seq_num) (where (not-null seq_num))))
    (expect (counterexample (witness lh-x (exists-row r issue pre (= r.state (enum row-state deleted)))))))
  (invariant n8 (about (op c-create)) (shape step)
    (assume (not (responds 201)))
    (claim (= (rows issue post) (rows issue pre)))
    (expect pass))
  (lemma l1 (twin n1) (uses q-max-axioms))
  (asis-equiv ae-1 (php "orderBy desc first" (cite "IssueRepository.php:1414")) (spec (q-max)) (why "x") (corpus c7-max-vs-desc-first))
  (fixture fx (db tenant)
    (rows issue (id 1) (project_id 70301) (name "GI-001") (seq_num 1) (state -1)))
  (scenario sc (fixture fx) (tenant-param has-issue-name-unique false)
    (flags (multi-equipment-issues false)) (actor 6 (permissions))
    (request c-create (path (project_id 70301)) (body (description "x")))
    (expect (status 201) (row issue (id 2) (seq_num 2))))
END-OF-CORPUS
  ))
  (define corpus-draft (dedent #<<END-OF-DRAFT
  (spec-module corpus-draft (language g2s 1) (draft))
  (query q-status (db tenant) (params (p project-id)))
  (op v
    (input (status (option text10) (in body)))
    (body
      (collect-errors errs
        (check status (decode-vocab st status-code status (q-status project_id) (or (fail validation (field status)))))
        (then
          (swallow (as wh) (catches throwable) (holes lh-x) (default n none) (let n 1))
          (respond 201 (record (ok 1)))))))
END-OF-DRAFT
  ))
  (define k12-stub (dedent #<<END-OF-STUB
  (spec-module v3-common-stub (language g2s 1))
  \\ Names the K12 excerpt elides (DSL-KERNEL K12, "Elided from this excerpt"): v3-common / G2S-11.
  (query q-status-workflow (db tenant) (params (p project-id)))
  (query q-priority-list (db tenant) (params (p project-id)))
  (formatter issue-response-v3 ((r issue)) issue-json (to-text r.id))
  \\ KERNEL-GAP placeholders (Recheck N3: no construct-table row). Declared here only so that the
  \\ rest of K12 can be linted; G2S-11 defines or rewrites each one.
  (formatter pipeline-actor () user-id (to-text 0))
  (formatter from-instant ((t instant)) datetime (to-text t))
  (formatter val ((o i64)) i64 (to-text o))
END-OF-STUB
  ))
  ;; DSL-KERNEL.md (sha256 bd3179ba1403514bf5afa3045cabbbc22f403b00c60694ad0d2cffa45a39f0d5) K12,
  ;; lines 482-646 (module) and 652-718 (invariants), verbatim except one recorded substitution:
  ;; the upper-case issue-tracker prefix of the ticket strings is written TICKET- (the repo's
  ;; commit guard blocks the tracker name). Strings and comments only; no finding changes.
  (define k12 (dedent #<<END-OF-K12
  (spec-module v3-issues-c7 (language g2s 1) (imports (v3-common (sha256 "<pinned>"))))
  \\ From v3-common (elided here): project-id user-id issue-id issue-code issue-name-text text255 text8191
  \\ text127 text128 bool01 permission-name lessons-label issue-status-code issue-priority ymd; envelopes and http-errors (unauthorized not-found-mw
  \\ not-found-ctl forbidden-project rate-limited insufficient-scope validation db-rejected write-conflict
  \\ lock-busy server-error); sql-errors; env-outcomes; session S0; ports flags clock entropy audit.

  (type seq-num  (int 32 signed))                                 \\ issue.seq_num int NOT NULL
  (type proj-seq (int 32 signed))                                 \\ issue.proj_seq_num int NULL
  (type row-state (enum (storage int) (active 1) (inactive 0) (deleted -1) (archived -2)
                        (imported -3) (service-user -4) (procore-user -6)))   \\ State.php:16-22

  (table issue (db tenant)
    (refine (state row-state) (seq_num seq-num) (proj_seq_num (option proj-seq)))
    (context (project-key project_id)))
  (table project (db tenant) (refine (show_issue_lessons_learned bool01)))

  (legacy lr-11 issue (in state (lits 1 0 -1 -2 -3 -4 -6)) refuse
    (why "State.php:16-22; issue.state tinyint NOT NULL DEFAULT '0' admits other values"))
  (legacy lr-09c project (like-param-refined default_issue_code) refuse
    (why "IssueRepository.php:1417 LIKE '%code%' with the code unescaped: % and _ in a code are wildcards"))

  (port access (kind control-read) (sync sync)                    \\ Laratrust hasPermission; memo per request [I]
    (op has-permission (in (record (user user-id) (perm permission-name))) (out bool))
    (phase pre-tx in-tx) (failure (propagate 500)) (memo per-request) (dry-run execute)
    (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))
  (port feature-config (kind control-read) (sync sync)            \\ FeatureConfigManager::getConfigProperty
    (op issue-management-on (in project-id) (out bool)
        (codec (php-json-decode general-config (on-invalid no-keys)) (php-loose-eq 1)))  \\ RATIFY+ OPEN 6
    (phase pre-tx) (failure (propagate 500)) (memo per-request) (dry-run execute)
    (scope-key project) (model kv-with-ttl) (verify forall-valuations))
  (port issue-events (kind enqueue) (sync async)                  \\ IssueWebhookObserver -> WebhookEventListener
    (op created (in (record (issue-id issue-id))) (out unit))
    (phase post-commit) (legacy-phase in-tx)                      \\ as-is: fan-out and enqueue before commit
    (failure swallow) (requires-sweeper false)                    \\ [I] nothing re-enqueues a lost kick
    (idempotency none) (dry-run suppress) (scope-key (tenant project))
    (delivery best-effort) (domain (issue-id))                    \\ [I] delivery class: G2E decides (webhook window OPEN)
    (model scripted-fanout)       \\ G2E: flag api-v3-webhook-delivery(company, project); live subscriptions;
                                  \\ one webhook_events row + one DeliverWebhook per subscription; errors swallowed
    (crash-points (enqueue-before-commit) (commit-after-enqueue))
    (verify forall-valuations))

  (qfn draft-visible ((r issue) (actor user-id) (show bool))
    (or show (or (> r.status 0) (and (= r.status 0) (or (= r.created_by_user_id actor) (= r.reported_by actor))))))

  (query q-project-c7 (db tenant) (params (p project-id))
    (body (select (where (from project pr) (= pr.id p))
                  (default_issue_status pr.default_issue_status) (show_ll pr.show_issue_lessons_learned)))
    (result (record (default_issue_status text128 always) (show_ll bool always))) (cardinality zero-or-one))
  (query q-project-code (db tenant) (params (p project-id))
    (body (select (where (from project pr) (= pr.id p)) (code pr.default_issue_code)))
    (result (record (code issue-code always))) (cardinality zero-or-one))
  (query q-max-seq-visible (db tenant) (params (p project-id) (code issue-code) (actor user-id) (show bool))
    (body (group (where (from issue i) (and (= i.project_id p) (contains i.name code)
                                            (= i.state (enum row-state active)) (draft-visible i actor show)))
                 (keys) (aggs (m (max i.seq_num)))))
    (result (record (m (option seq-num) nullable))) (cardinality one))
  (query q-max-pseq-visible (db tenant) (params (p project-id) (actor user-id) (show bool))
    (body (group (where (from issue i) (and (= i.project_id p) (= i.state (enum row-state active)) (draft-visible i actor show)))
                 (keys) (aggs (m (max i.proj_seq_num)))))
    (result (record (m (option proj-seq) nullable))) (cardinality one))

  (asis-equiv ae-max-desc-first
    (php "where(...)->orderBy(c,'desc')->first(); (int)$row->c, or 0 when no row" (cite "IssueRepository.php:1414-1429; IssueSequenceAllocator.php:146-165"))
    (spec (q-max-seq-visible q-max-pseq-visible))
    (why "NULLs sort last under DESC, so the first row holds MAX(c); no row or an all-NULL column gives (int)null + 1 = 1 = next-*(none)")
    (corpus c7-max-vs-desc-first))
  (asis-equiv ae-code-twice
    (php "defaultIssueCode() read in reserve() and again in highestSeqNum()" (cite "IssueSequenceAllocator.php:110, :155"))
    (spec (read-one code q-project-code (project_id)))
    (why "both reads run in one transaction under REPEATABLE READ after the same snapshot point, so they agree [I]")
    (corpus c7-code-twice))

  (defn next-seq                                                  \\ PHP: (int)MAX + 1; (int)null + 1 = 1
    {(option seq-num) --> i64}
    [none]   -> 1
    [some M] -> (add M 1))                                        \\ exact int64; 2^31 reaches the insert as 1264
  (defn next-pseq
    {(option proj-seq) --> i64}
    [none]   -> 1
    [some M] -> (add M 1))

  (formatter issue-name ((code issue-code) (seq i64)) issue-name-text      \\ str_pad(seq, 3, '0', LEFT)
    (concat code "-" (pad-left-nontrunc (to-text seq) 3 "0")) (max-chars 31))   \\ 10 + 1 + 20 <= 127
  (formatter sort-code ((code issue-code) (seq i64)) text127
    (concat code "-" (pad-left-nontrunc (to-text seq) 4 "0")) (max-chars 31))

  (syntax (c7-numbering Gate MaxSeqQ MaxPseqQ)
    (seq (when Gate (lock got seq-lock project_id) (unless (some-is got 1) (fail lock-busy)))
         (read-one code q-project-code (project_id) (or (fail server-error)))   \\ ae-code-twice
         (read-one ms MaxSeqQ (project_id code.code actor show))
         (read-one mp MaxPseqQ (project_id actor show))
         (let seq  (next-seq ms.m))
         (let pseq (next-pseq mp.m))))

  (op c7-create-issue
    (route post "/api/v3/project/{project_id}/issues" (constraint project_id "[0-9]+"))
    (pipeline (authenticate public-api (on-fail unauthorized))
              (permission project_id (on-missing not-found-mw) (on-forbidden forbidden-project) (via access-cache))
              (dry-run (header "X-FG-Dry-Run") (outer-tx))
              (rate-limit oauth-client (on-deny rate-limited))
              (scope "issues:write" (on-fail insufficient-scope))
              (audit api-write))             \\ as-is order derived, unconfirmed: INV-10 [OPEN]; the pilot's order is dev-4222
    (input (project_id project-id (in path))
           (description (option text8191) (in body) (decode empty-to-null))
           (status (option text255) (in body) (decode php-empty-to-null))      \\ PHP empty(): "" and "0" are absent
           (priority (option text255) (in body) (decode php-empty-to-null))
           (lessons_learned (option lessons-label) (in body) (decode empty-to-null)))
    (body
      (let actor (pipeline-actor))                                \\ createOne: Auth::setUser(actor)
      (read-one pr q-project-c7 (project_id) (or (fail not-found-ctl)))
      (let-port im feature-config issue-management-on project_id)
      (let-port show access has-permission (record (user actor) (perm issue-show-draft)))
      (let-port fa flags enabled (record (key "multi-equipment-issues") (project (some project_id))))
      (let-port fb flags enabled (record (key "sdlcd-2889-renumber-observations") (project (some project_id))))
      (let-port now clock now unit)                               \\ flags are per-request memo: read position is immaterial
      (let-port uid entropy uuid4 unit)                           \\ Issue::creating sets uuid
      (collect-errors v              \\ [PROPOSED: OPEN 6] as-is reports every field error at once. If OPEN 6 is rejected:
                                     \\ fail-first `decode-vocab … (or (fail validation …))` + legacy-hole lh-multi-error,
                                     \\ and L3 compares the first field error only
        (check status
          (let label (get-or status pr.default_issue_status))
          (when (blank? label) (error status required))
          (decode-vocab st issue-status-code (trim label) (q-status-workflow project_id) (or (error status not-supported))))
        (check priority
          (decode-vocab pc issue-priority priority (q-priority-list project_id)
            (empty (default-codec priority-default-ladder))      \\ codec-rule registry entry (A10): 3 steps, 2 error outcomes
            (or (error priority not-supported))))
        (then
          (let ll (if (and pr.show_ll im) lessons_learned none))  \\ validateLessonsLearned elided; gate off = key dropped
          (tx (on-env deadlock) (on-env lock-wait-timeout)
            (c7-numbering (or fa fb) q-max-seq-visible q-max-pseq-visible)
            (insert ins issue
              (values (project_id project_id) (uuid (some uid)) (name (some (issue-name code.code seq))) (seq_num seq)
                      (proj_seq_num (some pseq)) (sort_code (some (sort-code code.code seq))) (state (enum row-state active))
                      (status (some st)) (priority pc) (description description) (lessons_learned ll)
                      (created_by_user_id (some actor)) (reported_by (some actor))
                      (reported_on (today-of now)) (created (from-instant now)) (modified (from-instant now)))
              (on (sql-err s) (fail db-rejected (cause s))))
            (emit issue-events created (record (issue-id ins.last-id)) (phase legacy-in-tx)))
          (read-one created q-issue-by-id (ins.last-id) (or (fail server-error)))
          (respond 201 (issue-response-v3 created) (serialize (reported_on f1-ymd) (created_at f2-iso-zulu)))))))

  (legacy-snapshot c7-create-issue dry-run (why "the dry-run outer tx may take its read view before GET_LOCK (C4) [I]; nothing persists"))

  (legacy-hole sdlcd-4228 (ticket "TICKET-4228") (bugs-md "BUGS.md:16") (summary "number reused after soft-delete; unlocked MAX+1 race with flags off"))
  (legacy-hole lh-nonactive (ticket tbd) (summary "an INACTIVE (column default), ARCHIVED, IMPORTED, SERVICE_USER or PROCORE_USER row holds the max"))
  (legacy-hole lh-multi-error (ticket tbd) (summary "fallback only if OPEN 6 is rejected: fail-first decoding reports one field error where PHP reports all"))
  (legacy-hole d-g03 (ticket "TICKET-4228 comment") (bugs-md "BUGS.md:43") (summary "another user's draft or a NULL-status row holds the max"))

  \\ The target policy (fg-f4 pilot), as a deviation module:
  (query q-max-seq-all (db tenant) (params (p project-id) (code issue-code) (actor user-id) (show bool))
    (body (group (where (from issue i) (and (= i.project_id p) (contains i.name code))) (keys) (aggs (m (max i.seq_num)))))
    (result (record (m (option seq-num) nullable))) (cardinality one))
  (query q-max-pseq-all (db tenant) (params (p project-id) (actor user-id) (show bool))
    (body (group (where (from issue i) (= i.project_id p)) (keys) (aggs (m (max i.proj_seq_num)))))
    (result (record (m (option proj-seq) nullable))) (cardinality one))
  (deviation dev-4228-fix (of c7-create-issue) (status proposed) (owner fg-f4)
    (replace (c7-numbering (or fa fb) q-max-seq-visible q-max-pseq-visible) (c7-numbering true q-max-seq-all q-max-pseq-all))
    (why "lock always; MAX over every row of the project in every state and status (pilot AX-LOCK, AX-SLOT)"))

  \\ Elided from this excerpt, and completed in G2S-11 / by fg-f4 (each is ratified construct use, no new form):
  \\ issue_type (default type, enabled types), issue_root_cause, schedule/cost impact + days/value impact,
  \\ assigned_to (responsibility), drawing_ref/spec_ref/internal_ref (+ legacy '#' aliases, trim), recommended_action,
  \\ reported_on / resolution_due date-input, validateLessonsLearned(+Text), the queries q-status-workflow,
  \\ q-priority-list and q-issue-by-id, the codec-rule priority-default-ladder, issue-response-v3, seq-lock.
  (invariant n1-fresh-visible (about (op c7-create-issue)) (shape step)
    (assume (responds 201))
    (claim (forall-row r issue pre
             (implies (and (= r.project_id project_id) (= r.state (enum row-state active))
                           (true? (draft-visible r actor show)) (not-null r.proj_seq_num))
                      (gt pseq (val r.proj_seq_num)))))
    (expect pass))

  (invariant n2-collisions-only-with-hidden-rows (about (op c7-create-issue)) (shape step)
    (assume (responds 201))
    (claim (forall-row r issue pre
             (implies (and (= r.project_id project_id) (true? (= r.proj_seq_num pseq)))
                      (not (and (= r.state (enum row-state active)) (true? (draft-visible r actor show)))))))
    (expect pass))

  (invariant n3-proj-seq-unique-naive (about (op c7-create-issue)) (shape inductive)
    (relies lr-11)          \\ G2S-C5: the unsat leg needs lr-11; the computed minimal citation set must equal this
    (claim (unique issue (group project_id) (key proj_seq_num) (where (not-null proj_seq_num))))
    (expect (counterexample
      (witness sdlcd-4228   (exists-row r issue pre (and (= r.project_id project_id) (true? (= r.proj_seq_num pseq))
                                                         (= r.state (enum row-state deleted)))))
      (witness lh-nonactive (exists-row r issue pre (and (= r.project_id project_id) (true? (= r.proj_seq_num pseq))
                                                         (in r.state (enum row-state inactive) (enum row-state archived)
                                                                     (enum row-state imported) (enum row-state service-user)
                                                                     (enum row-state procore-user)))))
      (witness d-g03        (exists-row r issue pre (and (= r.project_id project_id) (true? (= r.proj_seq_num pseq))
                                                         (= r.state (enum row-state active)) (not (true? (draft-visible r actor show)))))))))

  (invariant n4-name-unique-when-indexed (about (op c7-create-issue)) (shape inductive)
    (assume (tenant-param has-issue-name-unique))
    (claim (unique issue (group project_id) (key name) (where (not-null name))))
    (expect pass))

  (invariant n5-stuck-400 (about (op c7-create-issue)) (shape step)
    (assume (and (tenant-param has-issue-name-unique) (reaches insert ins)
                 (exists-row r issue pre (and (= r.project_id project_id) (true? (= r.name (issue-name code.code seq)))))))
    (claim (and (responds-error db-rejected) (= (rows issue post) (rows issue pre))))
    (expect pass))           \\ the auto-increment advance on 1062 is D-C6 corpus evidence, not part of this claim (OPEN 8)

  (invariant n6-target-unique (about (op c7-create-issue (deviation dev-4228-fix))) (shape inductive)
    (claim (unique issue (group project_id) (key proj_seq_num) (where (not-null proj_seq_num))))
    (expect pass))

  (invariant n7-no-race (about (ops c7-create-issue c7-create-issue)) (shape trace)
    (claim (unique issue (group project_id) (key proj_seq_num) (where (not-null proj_seq_num))))
    (expect (counterexample (witness sdlcd-4228 (flags-off fa fb)))))

  (invariant n8-error-leaves-issue-unchanged (about (op c7-create-issue)) (shape step)   \\ pilot AX-ERR / neg-error-mutates
    (assume (not (responds 201)))
    (claim (= (rows issue post) (rows issue pre)))
    (expect pass))

  (lemma l1-max-plus-one-fresh (twin n1-fresh-visible) (uses q-max-axioms))   \\ goal generated from n1; SUPPORTING only

  (fixture fx-4228 (db tenant)
    (rows project (id 70301) (default_issue_code "GI") (default_issue_status "Open") (show_issue_lessons_learned 0) (state 1))
    (rows issue (id 1) (project_id 70301) (name "GI-001") (seq_num 1) (proj_seq_num 1) (state 1) (status 1) (priority 2) (created_by_user_id 6) (reported_by 6)
                (id 2) (project_id 70301) (name "GI-002") (seq_num 2) (proj_seq_num 2) (state -1) (status 1) (priority 2) (created_by_user_id 6) (reported_by 6)))
    \\ plus the status workflow and priority list rows for project 70301 ("Open" -> 1; the factory priority list): elided
  (scenario sc-4228-unindexed (fixture fx-4228) (tenant-param has-issue-name-unique false)
    (flags (multi-equipment-issues false) (sdlcd-2889-renumber-observations false) (api-v3-webhook-delivery false))
    (actor 6 (permissions)) (request c7-create-issue (path (project_id 70301)) (body (description "x")))
    (expect (status 201) (row issue (id 3) (proj_seq_num 2) (name "GI-002"))))
  (scenario sc-4228-indexed (fixture fx-4228) (tenant-param has-issue-name-unique true)   \\ G2S-C17: now defined
    (flags (multi-equipment-issues false) (sdlcd-2889-renumber-observations false) (api-v3-webhook-delivery false))
    (actor 6 (permissions)) (request c7-create-issue (path (project_id 70301)) (body (description "x")))
    (expect (status 400) (error db-rejected) (rows issue unchanged)))   \\ GI-002 is held by the DELETED row: 1062
END-OF-K12
  ))
)

(module+ test
  (require rackunit file/sha1)
  (define t (read-table))
  (define (lint s #:callables [c '()]) (lint-text s #:table t #:callables c))
  (define (codes s #:callables [c '()])
    (sort (remove-duplicates (map diag-code (lint s #:callables c))) symbol<?))
  (define hdr "(spec-module m (language g2s 1))\n")
  (define (m . forms) (apply string-append hdr forms))
  (define (body . stmts) (m "(op o (body " (apply string-append stmts) "))\n"))
  (define sig "{seq-num --> i64}")
  ;; a ban and its repaired twin: the ban gives exactly WANT, the twin nothing
  (define-syntax-rule (pair label want bad-src ok-src)
    (begin (check-equal? (codes bad-src) want (format "~a: rejected with ~a" label want))
           (check-equal? (codes ok-src) '() (format "~a: repaired twin accepted" label))))

  ;; ---- the lint's own grammar data is grounded in the construct table
  (define heads (for/list ([r (table-rows t)] #:unless (eq? (row-head r) '-)) (row-head r)))
  (for ([h (append binder-heads '(select fail on read-one read-page unique group where)
                   (map car clause-forms) (map cadr clause-forms))])
    (check-not-false (memq h (append heads '(module))) (format "~a is a table row head" h)))
  (for ([cf clause-forms])
    (check-true (for/or ([r (table-rows t)]) (eq? (row-ctx r) (cadr cf)))
                (format "clause form ~a has rows with ctx ~a" (car cf) (cadr cf))))
  (for ([h (append shen-denylist '(+ - * /))])
    (check-false (memq h heads) (format "banned head ~a is no construct-table row head" h)))

  ;; ---- G2S-02 must-fail controls, one per ban, each with its repaired twin
  (pair "datatype" '(banned-head not-top) (m "(datatype foo)\n") (m "(type foo (int 32 signed))\n"))
  (pair "defmacro" '(banned-head not-top) (m "(defmacro foo)\n") (m "(syntax (foo X) (seq X))\n"))
  (pair "define" '(banned-head not-top) (m "(define f X -> X)\n") (m "(defn f " sig " X -> X)\n"))
  (pair "eval" '(banned-head) (body "(let x (eval y))") (body "(let x y)"))
  (pair "cases" '(banned-head) (body "(let x (cases a b))") (body "(let x (if a b c))"))
  (pair "cond" '(banned-head) (body "(let x (cond a b))") (body "(let x (if a b c))"))
  (pair "raw +" '(raw-arith) (body "(let x (+ a 1))") (body "(let x (add a 1))"))
  (pair "raw + in defn" '(raw-arith) (m "(defn f " sig " X -> (+ X 1))\n") (m "(defn f " sig " X -> (add X 1))\n"))
  (pair "int64 literal" '(int-bound) (body "(let x 9223372036854775807)")
        (body "(let x (i64 \"9223372036854775807\"))"))
  (pair "2^61 in a defn" '(int-bound) (m "(defn f " sig " X -> (sub X 2305843009213693952))\n")
        (m "(defn f " sig " X -> (sub X 2305843009213693951))\n"))
  (pair "-2^61" '(int-bound) (body "(let x -2305843009213693952)") (body "(let x -2305843009213693951)"))
  (for ([tok '("1e3" "1e19" ".5" "+5" "1.0" "-1.5" "--1" "2x")])
    (pair tok '(numeric-token) (body "(let x " tok ")") (body "(let x 1000)")))
  (pair "c# in a string" '(string-escape) (body "(let x \"ab c#34; cd\")") (body "(let x \"ab cd\")"))
  (pair "[ outside a defn" '(bracket) (body "(let x [some 1])") (body "(let x (some 1))"))
  (pair "{ outside a defn" '(bracket) (body "(let x {seq-num})") (body "(let x seq-num)"))
  (pair "| outside a defn" '(bracket) (body "(let x (some a | b))") (body "(let x (some a))"))
  (pair "recursive defn" '(defn-recursion) (m "(defn f " sig " X -> (f X))\n")
        (m "(defn f " sig " X -> (g X))\n(defn g " sig " X -> (add X 1))\n"))
  (pair "two-defn cycle" '(defn-cycle) (m "(defn f " sig " X -> (g X))\n(defn g " sig " X -> (f X))\n")
        (m "(defn f " sig " X -> (g X))\n(defn g " sig " X -> (add X 1))\n"))
  (pair "three-defn cycle" '(defn-cycle)
        (m "(defn f " sig " X -> (g X))\n(defn g " sig " X -> (h X))\n(defn h " sig " X -> (f X))\n")
        (m "(defn f " sig " X -> (g X))\n(defn g " sig " X -> (h X))\n(defn h " sig " X -> X)\n"))
  (pair "DV-1 div" '(defn-operator) (m "(defn f " sig " X -> (div X 2))\n") (m "(defn f " sig " X -> (sub X 2))\n"))
  (pair "DV-1 mul" '(defn-operator) (m "(defn f " sig " X -> (mul X 2))\n") (m "(defn f " sig " X -> (add X X))\n"))
  (pair "spec->lab reference" '(lab-ref)
        "(spec-module m (language g2s 1) (imports (helpers (sha256 \"00\") (file \"helpers.lab.shen\"))))\n"
        "(spec-module m (language g2s 1) (imports (helpers (sha256 \"00\") (file \"helpers.g2s.shen\"))))\n")
  ;; CV-2 (lint leg): a PROPOSED construct outside a (draft) module
  (define ce "(op o (body (collect-errors v (check status (fail validation (field status))) (then (respond 201 (record (ok 1)))))))\n")
  (pair "CV-2 collect-errors" '(draft-gate) (m ce) (string-append "(spec-module m (language g2s 1) (draft))\n" ce))
  (define sw "(op o (body (swallow (as wh) (catches throwable) (holes lh-x) (let x 1))))\n")
  (pair "CV-2 holes" '(draft-gate) (m sw) (string-append "(spec-module m (language g2s 1) (draft))\n" sw))

  ;; ---- further rules
  (pair "defn calls a formatter" '(defn-operator)
        (m "(formatter fm ((s i64)) text10 (to-text s) (max-chars 10))\n(defn f " sig " X -> (fm X))\n")
        (m "(formatter fm ((s i64)) text10 (to-text s) (max-chars 10))\n(defn f " sig " X -> X)\n"))
  (pair "defn text op" '(defn-operator) (m "(defn f " sig " X -> (concat X X))\n") (m "(defn f " sig " X -> X)\n"))
  (pair "defn ctor term" '(defn-ctor) (m "(defn f " sig " X -> [txt X])\n") (m "(defn f " sig " X -> [some X])\n"))
  (pair "defn signature" '(defn-signature) (m "(defn f X -> X)\n") (m "(defn f " sig " X -> X)\n"))
  (pair "two signatures" '(defn-signature) (m "(defn f " sig " " sig " X -> X)\n") (m "(defn f " sig " X -> X)\n"))
  (pair "nested defn in a body" '(bracket not-top)
        (body "(let x (defn g {i64 --> i64} X -> [foo (div X 2)]))")
        (m "(defn g {i64 --> i64} X -> [some (sub X 2)])\n(op o (body (let x (g 1))))\n"))
  (pair "nested defn in a data clause" '(bad-clause bracket not-top)
        (m "(port p (kind enqueue) (defn g {i64 --> i64} X -> [some X]))\n")
        (m "(port p (kind enqueue))\n(defn g {i64 --> i64} X -> [some X])\n"))
  (pair "[ in a signature" '(bracket) (m "(defn f {[seq-num] --> i64} X -> X)\n") (m "(defn f " sig " X -> X)\n"))
  (pair "unknown head in a body" '(unknown-head) (body "(let x (frobnicate y))") (body "(let x (trim y))"))
  (pair "bad port clause" '(bad-clause) (m "(port p (kind enqueue) (colour red))\n") (m "(port p (kind enqueue) (delivery best-effort))\n"))
  (pair "bad input clause" '(bad-clause) (m "(op o (input (project_id project-id (from path))))\n")
        (m "(op o (input (project_id project-id (in path))))\n"))
  (pair "not top" '(not-top) (m "(let x 1)\n") (m "(config x bool)\n"))
  (pair "language" '(language) "(spec-module m (language g2s 2))\n" "(spec-module m (language g2s 1))\n")
  (pair "dunder" '(name-dunder) (body "(let a__b 1)") (body "(let a_b 1)"))
  (pair "@p head" '(banned-head) (body "(let x (@p a b))") (body "(let x (record (a a) (b b)))"))
  (pair "set head" '(banned-head) (body "(let x (set y 1))") (body "(let x (put y 0 1))"))
  (check-equal? (codes (body "(let x \"open")) '(lexical) "unterminated string")
  (check-equal? (codes (m "\\* open comment")) '(lexical) "unterminated comment")
  (check-equal? (codes (body "(let x (add a 1)")) '(lexical) "unbalanced")
  (check-equal? (codes (body "(let x \"\uFFFD\")")) '(lexical) "invalid UTF-8 decodes to U+FFFD")
  (check-equal? (codes (body "(let x \"[0-9]+ {} | \\\\ not a comment\")")) '() "brackets inside a string")
  (check-equal? (codes (m "\\\\ (define x 1) [ 1e3 \"c#34;\"\n\\* (eval y) *\\\n")) '() "comments are skipped")
  ;; ---- reader fidelity (Shen 43.7 reader.shen): the lint splits tokens where Shen does
  (pair "comma splits a float" '(lexical numeric-token) (body "(let x a,1e19)") (body "(let x a)"))
  (pair "semicolon splits an int64" '(int-bound lexical) (body "(let x a;9223372036854775807)") (body "(let x a)"))
  (pair "semicolon hides eval in a binder" '(banned-head lexical)
        (body "(insert i t (values (eval;q y)))") (body "(insert i t (values (q y)))"))
  (pair "semicolon hides define in a data clause" '(banned-head lexical)
        (m "(port p (kind (define;f X -> X)))\n") (m "(port p (kind enqueue))\n"))
  (pair "colon splits a head" '(banned-head lexical) (body "(let x (eval:y))") (body "(let x (trim y))"))
  (pair "line comment ends at TAB" '(banned-head not-top)
        (m "\\\\ note\t(define f X -> X)\n") (m "\\\\ note (define f X -> X)\n"))
  (pair "line comment ends at CR" '(banned-head not-top)
        (m "\\\\ note\r(datatype foo)\n") (m "\\\\ note (datatype foo)\n"))
  (pair "vector literal" '(lexical) (body "(let x <>)") (body "(let x a)"))
  (pair "dollar splice" '(banned-head) (body "(let x ($ abc))") (body "(let x (trim abc))"))
  (pair "caret" '(lexical) (body "(let x a^b)") (body "(let x a-b)"))
  (pair "lone backslash" '(lexical) (body "(let x a\\b)") (body "(let x a/b)"))
  (pair "form feed is no whitespace" '(lexical) (body "(let x\fa)") (body "(let x a)"))
  (pair "non-ASCII outside a string" '(lexical) (body "(let x caf\u00e9)") (body "(let x \"caf\u00e9\")"))
  (pair "NUL in a string" '(lexical) (body "(let x \"c\u0000#34;\")") (body "(let x \"c34;\")"))
  (check-not-false (memq 'lexical (codes (m "\\* a \\* b *\\ c *\\\n"))) "nested comment opener")
  ;; binding positions are not calls: an unknown binder name is fine, the same name as a call is not
  (check-equal? (codes (body "(insert ins issue (values (frobnicate 1)))")) '() "binding: values names are not calls")
  (check-equal? (codes (body "(insert ins issue (values (a (frobnicate 1))))")) '(unknown-head))
  (check-equal? (codes (body "(read-one r q (frobnicate 1) (or (fail server-error)))")) '() "binding: read-one argument tuple")
  (check-equal? (codes (body "(fail db-rejected (cause s))")) '() "binding: fail arguments")
  (check-equal? (codes (body "(let k (case m (done 1) (else 0)))")) '() "binding: case arm tags are not calls")
  (check-equal? (codes (body "(let k (case (frobnicate m) (done 1) (else 0)))")) '(unknown-head) "case: the scrutinee is a call position")
  (check-equal? (codes (body "(let k (case m (done (frobnicate 1)) (else 0)))")) '(unknown-head) "case: an arm's value is a call position")
  (check-equal? (codes (body "(fail db-rejected (cause (frobnicate s)))")) '(unknown-head))
  (check-equal? (codes (body "(insert i t (values) (on (sql-err s) (fail db-rejected (cause s))))")) '() "binding: the on pattern")
  ;; DML clause spelling (DECIDE orchestrator rulings 2026-12-10, 12-10b, 12-10c): assign/touch children bind columns
  (check-equal? (codes (body "(update-present u t (where (= (col id) (arg id))) (assign (frobnicate 1)) (touch (m (col m))))")) '()
                "binding: assign/touch column names are not calls; col and arg are known heads")
  (check-equal? (codes (body "(update-dirty u t (where (= (col id) (arg id))) (assign (a (frobnicate 1))))")) '(unknown-head))
  ;; imports supply callables
  (check-equal? (codes (body "(let x (issue-response-v3 y))")) '(unknown-head))
  (check-equal? (codes (body "(let x (issue-response-v3 y))") #:callables '(issue-response-v3)) '())
  (check-equal? (module-callables "(defn a {i64 --> i64} X -> X)(qfn b () true)(formatter c () t x)(query d (db tenant))(syntax (e X) X)(port f (kind enqueue))" t)
                '(a b c d e))

  ;; ---- allowed-form corpus: every top form, binding positions, and the DECIDE.md rulings
  ;; (swallow with catches/default, the tx-lost post-state, (requires dev-...), the CR-11b
  ;; pipeline order, explicit webhook statements in the tx, legacy-backed refine, i64/dec)
  (check-equal? (lint corpus) '() "allowed-form corpus")
  (check-equal? (lint corpus-draft) '() "allowed-form corpus, draft-only constructs")
  (check-equal? (codes (string-replace corpus-draft "(draft)" "")) '(draft-gate)
                "the same draft corpus without (draft) is CV-2 red")

  ;; ---- DSL-KERNEL K12 (bd3179ba..., lines 482-646 and 652-718), verbatim up to the TICKET- prefix
  (check-equal? (bytes->hex-string (sha256-bytes (string->bytes/utf-8 (string-append k12 "\n"))))
                "10542072ff58251c74832711dea329ce81b849c87d18e410adbf026d0349dbf7"
                "k12 is the excerpt (TICKET- prefix substituted)")
  ;; Recheck N3: the verbatim excerpt breaks the ratified bans (error heads; collect-errors
  ;; outside (draft)), calls three names it elides, and uses four forms with no table row.
  (check-equal? (map (lambda (d) (list (diag-line d) (diag-code d))) (lint k12))
                '((109 unknown-head) (117 draft-gate) (122 banned-head) (123 banned-head) (123 unknown-head)
                  (125 unknown-head) (126 unknown-head) (127 banned-head) (137 unknown-head) (137 unknown-head)
                  (141 unknown-head) (171 unknown-head) (232 banned-head))
                "verbatim K12: exactly the N3 findings")
  (check-equal? (sort (remove-duplicates (filter values (map (lambda (d) (let ([m (regexp-match #rx"^unknown head [(]([^ ]+) " (diag-msg d))]) (and m (cadr m))))
                                                            (lint k12))))
                      string<?)
                '("empty" "from-instant" "issue-response-v3" "pipeline-actor" "q-priority-list" "q-status-workflow" "val"))
  ;; The accepted form: the stub declares the names K12 elides plus the N3 gap placeholders,
  ;; and six textual deltas apply the ratified bans. Each delta matches exactly once.
  (define (replace-once s from to)
    (check-equal? (length (regexp-match-positions* (regexp-quote from) s)) 1 (format "delta matches once: ~a" from))
    (string-replace s from to #:all? #f))
  (define k12-deltas
    '(("(imports (v3-common (sha256 \"<pinned>\"))))" "(imports (v3-common (sha256 \"<pinned>\"))) (draft))")
      ("(when (blank? label) (error status required))" "(when (blank? label) (fail validation (field status) (rule required)))")
      ("(or (error status not-supported))" "(or (fail validation (field status) (rule not-supported)))")
      ("(or (error priority not-supported))" "(or (fail validation (field priority) (rule not-supported)))")
      ("(empty (default-codec priority-default-ladder))" "")
      ("(error db-rejected)" "(responds-error db-rejected)")))
  (define k12-fixed (for/fold ([s k12]) ([d k12-deltas]) (replace-once s (car d) (cadr d))))
  (define stub-callables (module-callables k12-stub t))
  (check-equal? (lint k12-stub) '() "the stub lints clean")
  (check-equal? (lint k12-fixed #:callables stub-callables) '() "K12 with the N3 deltas and the stub is accepted")
  (check-equal? (map diag-code (lint k12-fixed)) '(unknown-head unknown-head unknown-head unknown-head unknown-head unknown-head unknown-head)
                "without the stub only the elided and gap names remain"))

(module+ main
  (define-values (imports files)
    (let loop ([as (vector->list (current-command-line-arguments))] [im '()] [fs '()])
      (cond [(null? as) (values (reverse im) (reverse fs))]
            [(and (equal? (car as) "--import") (pair? (cdr as))) (loop (cddr as) (cons (cadr as) im) fs)]
            [else (loop (cdr as) im (cons (car as) fs))])))
  (when (null? files)
    (eprintf "usage: racket compiler/lang/g2s-lint.rkt [--import FILE]... FILE...\n")
    (exit 2))
  (define t (read-table))
  (define red
    (for/fold ([red #f]) ([p files])
      (define ds (lint-file p #:table t #:imports imports))
      (for ([d ds]) (printf "~a:~a: ~a: ~a\n" p (diag-line d) (diag-code d) (diag-msg d)))
      (when (null? ds) (printf "PASS g2s-lint: ~a\n" p))
      (or red (pair? ds))))
  (when red (exit 1)))
