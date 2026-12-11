#lang rosette
(require "sequent.rkt" "kir-verify.rkt" "kir-sig.rkt" "kir-interp.rkt" "kir-dom.rkt" racket/match)
(provide kir-rules rule-vars)

;; These rules run under kir-verify, which supplies the signature (rule-sig) and
;; the symbolic environment (rule-vars). Outside it they fail closed.
(define (the-sig)
  (or (rule-sig) (error 'derive "no signature in scope; these rules run only under kir-verify")))
(define (state-field? x) (and (string? x) (eq? (sig-sort (the-sig) x) 'array)))

(define-rule (truth G derive) #t () => (term 'bool #t))
(define-rule (falsity G derive) #f () => (term 'bool #f))
(define-rule (integer G derive) (? exact-integer? n) () => (term 'int n))
(define-rule (array-var G derive) (? state-field? x) () => (term 'array x))
(define-rule (variable G derive) (? string? x) () => (term 'int x))

(define-rule (array-get G derive) (list "get" a i)
  ([arr <- G a 'array] [idx <- G i 'int])
  => (term 'int (list "get" (term-value arr) (term-value idx))))

(define-rule (array-set G derive) (list "set" a i v)
  ([arr <- G a 'array] [idx <- G i 'int] [val <- G v 'int])
  => (term 'array (list "set" (term-value arr) (term-value idx) (term-value val))))

(define-rule (array-sum G derive) (list "sum" a)
  ([arr <- G a 'array])
  => (term 'int (list "sum" (term-value arr))))

(define (condition-value c)
  (term-value (expect (k-eval D-sym/no-check (the-sig) (term-value c) (rule-vars) #t) 'bool)))

;; ["if", c, a, b] (G2-14, the one new K-IR form): the arms are elaborated under
;; G /\ c and G /\ not c, and must have the same sort (kir-interp relies on it:
;; D-conc runs one arm only).
(define (conditional G derive source)
  (match source
    [(list "if" c a b)
     (define test (expect (derive G c) 'bool))
     (define v (condition-value test))
     (define then (derive (&& G v) a))
     (define else (expect (derive (&& G (! v)) b) (term-sort then)))
     (term (term-sort then) (list "if" (term-value test) (term-value then) (term-value else)))]
    [_ #f]))

;; Derived operators (G2-DESIGN §2.3, 0 trusted lines): elaborated onto K-IR forms.
;; a < b is b > a, a >= b is b <= a, not a is (if a #f #t), and or (n-ary, like
;; and) is (if a #t (or b ...)); laziness is inherited from `if`.
(define (derived G derive source)
  (match source
    [(list "<" a b) (derive G (list ">" b a))]
    [(list ">=" a b) (derive G (list "<=" b a))]
    [(list "not" a) (derive G (list "if" a #f #t))]
    [(list "or" a b rest ...) (derive G (list "if" a #t (if (null? rest) b (list* "or" b rest))))]
    [_ #f]))

(define-rule (conjunction G derive) (list "and" a b rest ...)
  ([left <- G a 'bool]
   [right <- (&& G (term-value (expect (k-eval D-sym/no-check (the-sig) (term-value left) (rule-vars) #t) 'bool)))
          (if (null? rest) b (list* "and" b rest)) 'bool])
  => (term 'bool (list "and" (term-value left) (term-value right))))

(define-rule (arithmetic G derive) (list (and op (or "+" "-")) a b)
  ([left <- G a 'int] [right <- G b 'int])
  => (term 'int (list op (term-value left) (term-value right))))

(define-rule (comparison G derive) (list (and op (or "=" "!=" ">" "<=")) a b)
  ([left <- G a 'int] [right <- G b 'int])
  => (term 'bool (list op (term-value left) (term-value right))))

(define kir-rules
  (list truth falsity integer array-var variable array-get array-set array-sum
        conditional derived conjunction arithmetic comparison))

;; ---- G2-15: the type elaborator (support; G2-DESIGN §1.2, §2.1-2.5) ------------
;; elaborate-spec rewrites a typed spec into the erased spec kir-verify, kir-pe and
;; the lowerings read: every multi-word state field and input becomes its word
;; leaves (`leaf` segments, which kir-sig joins as <name>__<seg>..., with the
;; leaf's min/max), the signature gains `wf` (the wf_T conjuncts per state cell
;; and per input, as K-IR bool expressions), each row has one column per leaf, and
;; text literals become declared input words (top-level `interned`, A5/C22).
;; Single-word typed fields and ports keep their `type` (kir-sig erases them).
;; A spec without `types` is returned unchanged (eq?). The meaning of a typed
;; spec is the erased spec it elaborates to (written as <module>.kir.json);
;; spec-erasures gives kir-erase-check (trusted) the (words wf enc dec gen) of
;; every type, which it discharges.
;; Surface forms (G2-LANGUAGE §10): the K-IR forms, plus field, record, some,
;; none, get_or, case (enum or option scrutinee), enum, lit, patch_tag and
;; patch_or. Text compares by key, at equal collation only. Text and patch may
;; not be (part of) persistent state (KM-18).
(require (only-in "codec-ref.rkt" text-attrs tattrs-char-len tattrs-byte-len tattrs-trail-sp tattrs-max-cp
                  decode-literal days-from-civil)
         (only-in "diagnostics.rkt" current-stage current-rule raise-diagnostic exn:diagnostic?)
         "kir-erase-check.rkt" racket/list racket/string)
(provide elaborate-spec spec-erasures (struct-out some) (struct-out txt)
         (struct-out lay) type-layout enum-order)

(define (efail rule fmt . args)
  (parameterize ([current-stage "elaborate"] [current-rule rule])
    (raise-diagnostic (apply format fmt args))))

(struct some (v) #:transparent)                 ; option / patch value present
(struct txt (key char-len byte-len trail-sp max-cp) #:transparent)
;; kind: int bool enum date datetime timestamp instant text option patch record.
;; segs: the leaf segments per word; words: (lo hi) per word; wf: word exprs ->
;; conjuncts; enc/dec/gen: the value model (kir-erase-check). ty: the resolved
;; type (layout identity). sub: option/patch payload layout, record (name lay
;; presence) list, enum symbols in code order, or text collation.
(struct lay (kind segs words wf enc dec gen ty sub))

(define i64-max (sub1 (expt 2 63)))
(define i64-min (- (expt 2 63)))
(define (klit n) (cond [(>= n 0) n] [(= n i64-min) (list "-" (list "-" 0 i64-max) 1)] [else (list "-" 0 (- n))]))
;; Core K-IR only (wf is evaluated by k-eval without elaboration): binary `and`.
(define (conj es) (cond [(null? es) #t] [(null? (cdr es)) (car es)] [else (list "and" (car es) (conj (cdr es)))]))
(define (split-by counts xs)
  (if (null? counts) '() (cons (take xs (car counts)) (split-by (cdr counts) (drop xs (car counts))))))
(define (ctor u) (for/first ([k '(int newtype bool enum enum_open vocab decimal float text date datetime timestamp
                                   instant json record option patch variant array map cursor)]
                             #:when (and (hash? u) (hash-has-key? u k))) k))

(define (resolve types t)
  (let loop ([t t] [seen '()])
    (cond [(string? t)
           (when (member t seen) (efail "type" "type ~s is cyclic" t))
           (loop (hash-ref types (string->symbol t) (lambda () (efail "type" "unknown type ~s" t))) (cons t seen))]
          [(eq? (ctor t) 'newtype) (loop (hash-ref t 'of) seen)]
          [(ctor t) t]
          [else (efail "type" "no type constructor in ~s" t)])))

;; The code order of an enum's symbols: the declaration order (G2-DESIGN §1.2).
(define (enum-order syms) syms)
(define (enum-code l sym)
  (or (index-of (lay-sub l) sym) (efail "type" "~s is not a symbol of enum ~s" sym (lay-sub l))))

;; One word in lo..hi; enc/dec map a value to and from its word.
(define (word kind u lo hi [enc values] [dec values] [sub #f])
  (lay kind '(()) (list (list lo hi)) (lambda (ws) '())
       (lambda (v) (list (enc v))) (lambda (ws) (dec (car ws)))
       (lambda () (define-symbolic* x integer?) (values (dec x) (&& (<= lo x) (<= x hi)))) u sub))

(define (int-bounds u)
  (define b (hash-ref u 'int))
  (define bits (hash-ref b 'bits))
  (define tlo (if (hash-ref b 'signed) (- (expt 2 (sub1 bits))) 0))
  (define thi (min i64-max (sub1 (expt 2 (if (hash-ref b 'signed) (sub1 bits) bits)))))
  (values (hash-ref u 'min tlo) (hash-ref u 'max thi)))

(define us/day 86400000000)
(define date-lo (days-from-civil 1000 1 1))
(define date-hi (days-from-civil 9999 12 31))

(define (type-layout types t)
  (define u (resolve types t))
  (case (ctor u)
    [(int) (define-values (lo hi) (int-bounds u)) (word 'int u lo hi)]
    [(bool) (word 'bool u 0 1)]
    [(enum)
     (define syms (enum-order (map car (hash-ref u 'enum))))
     (define k (length syms))
     (define l (word 'enum u 0 (sub1 k)
                     (lambda (v) (for/all ([v v]) (or (index-of syms v) -1)))
                     (lambda (w) (for/fold ([acc (last syms)]) ([s syms] [i (in-naturals)]) (if (= w i) s acc)))
                     syms))
     l]
    [(date) (word 'date u date-lo date-hi)]
    [(datetime) (word 'datetime u (* date-lo us/day) (sub1 (* (add1 date-hi) us/day)))]
    [(timestamp) (word 'timestamp u 1000000 (+ (* 2147483647 1000000) 999999))]
    [(instant) (word 'instant u 0 i64-max)]
    [(text) (text-layout u)]
    [(option) (tagged 'option u (type-layout types (hash-ref u 'option)) 1)]
    [(patch) (tagged 'patch u (type-layout types (hash-ref u 'patch)) 2)]
    [(record) (record-layout types u)]
    [else (efail "erasure" "type ~s has no K-IR erasure in G2-15" t)]))

;; text: key (request-scoped interned id of key_c(x)), char_len, byte_len, trail_sp,
;; max_cp (G2-DESIGN §2.2). No text bytes enter K-IR.
(define (text-layout u)
  (define b (hash-ref u 'text))
  (define len (hash-ref b 'len))
  (define cs (hash-ref b 'charset "utf8mb4"))
  (define bmax (if (equal? (hash-ref b 'unit "char") "byte") len (* len (case cs [("utf8mb3") 3] [("latin1") 1] [else 4]))))
  (define cp (case cs [("utf8mb3") #xFFFF] [("latin1") #xFF] [else #x10FFFF]))
  (define words (list (list 0 i64-max) (list 0 len) (list 0 bmax) (list 0 len) (list 0 cp)))
  (define (ok k c by t m) (&& (<= t c) (<= c by) (=> (= c 0) (&& (= by 0) (= m 0)))))
  (lay 'text '(("key") ("char_len") ("byte_len") ("trail_sp") ("max_cp")) words
       (lambda (ws) (match ws [(list k c by t m) (list (list "<=" t c) (list "<=" c by)
                                                       (list "if" (list "=" c 0) (list "and" (list "=" by 0) (list "=" m 0)) #t))]))
       (lambda (v) (list (txt-key v) (txt-char-len v) (txt-byte-len v) (txt-trail-sp v) (txt-max-cp v)))
       (lambda (ws) (apply txt ws))
       (lambda ()
         (define xs (for/list ([_ words]) (define-symbolic* x integer?) x))
         (values (apply txt xs) (apply && (apply ok xs) (for/list ([x xs] [w words]) (&& (<= (first w) x) (<= x (second w)))))))
       u (hash-ref b 'collation #f)))

;; option (present = 1) and patch (absent 0, null 1, value 2): a tag word, then the
;; payload's words; the payload is canonical (all-minimum) unless present.
(define (tagged kind u p present)
  (define canon (map first (lay-words p)))
  (define (absent t) (if (and (eq? kind 'patch) (= t 1)) 'null (if (eq? kind 'patch) 'absent 'none)))
  (lay kind (cons '("tag") (for/list ([s (lay-segs p)]) (cons "val" s)))
       (cons (list 0 present) (lay-words p))
       (lambda (ws) (list (list "if" (list "=" (car ws) present) (conj ((lay-wf p) (cdr ws)))
                                (conj (for/list ([w (cdr ws)] [c canon]) (list "=" w (klit c)))))))
       (lambda (v) (for/all ([v v])
                     (cond [(some? v) (cons present ((lay-enc p) (some-v v)))]
                           [(eq? v 'null) (cons 1 canon)]
                           [else (cons 0 canon)])))
       (lambda (ws) (if (= (car ws) present) (some ((lay-dec p) (cdr ws))) (if (= (car ws) 1) (absent 1) (absent 0))))
       (lambda ()
         (define-symbolic* t integer?)
         (define-values (x pre) ((lay-gen p)))
         (values (if (= t present) (some x) (if (= t 1) (absent 1) (absent 0)))
                 (&& (<= 0 t) (<= t present) (=> (= t present) pre))))
       u p))

;; record: the fields' words, field-major in declaration order (G2-DESIGN §1.9).
(define (record-layout types u)
  (define fs (for/list ([f (hash-ref u 'record)])
               (match f
                 [(list (? string? n) t pres)
                  (define l (type-layout types t))
                  (unless (member pres '("always" "nullable" "omittable")) (efail "type" "record field ~a presence ~s" n pres))
                  (when (and (equal? pres "nullable") (not (eq? (lay-kind l) 'option)))
                    (efail "type" "nullable record field ~a must have an option type" n))
                  (list n l pres)]
                 [_ (efail "type" "bad record field ~s" f)])))
  (define counts (for/list ([f fs]) (length (lay-words (second f)))))
  (lay 'record (append* (for/list ([f fs]) (for/list ([s (lay-segs (second f))]) (cons (first f) s))))
       (append* (map (lambda (f) (lay-words (second f))) fs))
       (lambda (ws) (append* (for/list ([f fs] [w (split-by counts ws)]) ((lay-wf (second f)) w))))
       (lambda (v) (append* (for/list ([f fs] [x v]) ((lay-enc (second f)) x))))
       (lambda (ws) (for/list ([f fs] [w (split-by counts ws)]) ((lay-dec (second f)) w)))
       (lambda ()
         (define-values (xs ps) (for/lists (xs ps) ([f fs]) ((lay-gen (second f)))))
         (values xs (apply && ps)))
       u fs))

(define (single? l) (and l (= 1 (length (lay-words l)))))
(define (has-text? l)
  (case (lay-kind l)
    [(text) #t] [(option patch) (has-text? (lay-sub l))]
    [(record) (ormap (lambda (f) (has-text? (second f))) (lay-sub l))]
    [else #f]))
;; Value equality by layout (G2-LANGUAGE §1.1, G2-DESIGN §2.3): text by its key
;; only (the collation defines =: PAD SPACE, case and accent folding live in
;; key_c); option and patch by tag, then the payload when present; record by
;; field; any one-word leaf by its word. Not word-wise equality: two texts equal
;; under their collation may differ in char_len, trail_sp or max_cp.
(define (lay-eq l xs ys)
  (case (lay-kind l)
    [(text) (list "=" (car xs) (car ys))]
    [(option patch)
     (list "and" (list "=" (car xs) (car ys))
           (list "if" (list "=" (car xs) (second (car (lay-words l)))) (lay-eq (lay-sub l) (cdr xs) (cdr ys)) #t))]
    [(record)
     (define counts (for/list ([f (lay-sub l)]) (length (lay-words (second f)))))
     (conj (for/list ([f (lay-sub l)] [a (split-by counts xs)] [b (split-by counts ys)]) (lay-eq (second f) a b)))]
    [else (list "=" (car xs) (car ys))]))
(define (collations l)
  (case (lay-kind l)
    [(text) (list (lay-sub l))] [(option patch) (collations (lay-sub l))]
    [(record) (append-map (lambda (f) (collations (second f))) (lay-sub l))]
    [else '()]))
(define (has-patch? l)
  (case (lay-kind l)
    [(patch) #t] [(option) (has-patch? (lay-sub l))]
    [(record) (ormap (lambda (f) (has-patch? (second f))) (lay-sub l))]
    [else #f]))

;; ---- Expressions ----
;; An elaborated expression: its layout (#f: an untyped int, bool or array), whether
;; it is an array (a state field's cells), and one K-IR expression per word.
(struct ex (lay arr? es))

(define (plain x)
  (unless (or (not (ex-lay x)) (single? (ex-lay x)))
    (efail "form" "a ~a value is used where one word is expected" (lay-kind (ex-lay x))))
  (car (ex-es x)))
;; x's words as layout l (a one-word layout accepts an untyped word).
(define (as-lay l x)
  (cond [(and (not l) (not (ex-lay x))) (ex-es x)]
        [(and l (ex-lay x) (equal? (lay-ty l) (lay-ty (ex-lay x)))) (ex-es x)]
        [(and (single? l) (not (ex-lay x))) (ex-es x)]
        [else (efail "form" "expected ~a, got ~a" (and l (lay-kind l)) (and (ex-lay x) (lay-kind (ex-lay x))))]))
(define (need x kinds what)
  (unless (and (ex-lay x) (memq (lay-kind (ex-lay x)) kinds)) (efail "form" "~a needs a ~a value" what kinds))
  (ex-lay x))

(define (elab-expr types names e want)
  (define (el e [w #f]) (elab-expr types names e w))
  (define (typed l) (lambda (ws) (ex l #f ws)))
  (match e
    [(or (? boolean?) (? exact-integer?)) (ex #f #f (list e))]
    [(? string? x)
     ;; Leaf names are the elaborator's: a typed spec reaches leaves only through types.
     (when (regexp-match? #rx"__" x) (efail "name" "~s: __ names are elaborator leaves" x))
     (hash-ref names x (lambda () (ex #f #f (list x))))]
    [(list "get" a i)
     (define xa (el a))
     (ex (ex-lay xa) #f (for/list ([x (ex-es xa)]) (list "get" x (plain (el i)))))]
    [(list "set" a i v)
     (define xa (el a))
     (define ws (as-lay (ex-lay xa) (el v (ex-lay xa))))
     (ex (ex-lay xa) #t (for/list ([x (ex-es xa)] [w ws]) (list "set" x (plain (el i)) w)))]
    [(list "if" c a b)
     (define xa (el a want))
     (define xb (el b (or (ex-lay xa) want)))
     (define l (or (ex-lay xa) (ex-lay xb)))
     (ex l (ex-arr? xa) (for/list ([x (as-lay l xa)] [y (as-lay l xb)]) (list "if" (plain (el c)) x y)))]
    [(list (and op (or "=" "!=")) a b)
     (define xa (el a))
     (define xb (el b (ex-lay xa)))
     (define l (or (ex-lay xa) (ex-lay xb)))
     (cond
       [(and l (eq? (lay-kind l) 'text))
        (define lb (need xb '(text) op))
        (unless (equal? (lay-sub l) (lay-sub lb)) (efail "collation" "text compared under collations ~s and ~s" (lay-sub l) (lay-sub lb)))
        (ex #f #f (list (list op (car (ex-es xa)) (car (ex-es xb)))))]
       [else
        (define lb (ex-lay xb))
        (when (and l lb (has-text? l) (has-text? lb) (not (equal? (collations l) (collations lb))))
          (efail "collation" "text compared under collations ~s and ~s" (collations l) (collations lb)))
        (ex #f #f (list (cond [(single? l) (list op (car (as-lay l xa)) (car (as-lay l xb)))]
                              [(not l) (list op (car (ex-es xa)) (car (ex-es xb)))]
                              [else (define e (lay-eq l (as-lay l xa) (as-lay l xb)))
                                    (if (equal? op "=") e (list "not" e))])))])]
    [(list (and op (or "<" "<=" ">" ">=" "+" "-")) a b)
     (define (num x) (unless (or (not (ex-lay x)) (memq (lay-kind (ex-lay x)) '(int date datetime timestamp instant)))
                       (efail "form" "~a on a ~a value" op (lay-kind (ex-lay x))))
       (plain x))
     (ex #f #f (list (list op (num (el a)) (num (el b)))))]
    [(list (and op (or "and" "or" "not" "sum")) args ...) (ex #f #f (list (cons op (map (lambda (a) (plain (el a))) args))))]
    [(list "field" r f)
     (define xr (el r))
     (define fs (lay-sub (need xr '(record) "field")))
     (define i (or (index-where fs (lambda (x) (equal? (first x) f))) (efail "form" "no record field ~s" f)))
     (define counts (for/list ([x fs]) (length (lay-words (second x)))))
     (ex (second (list-ref fs i)) (ex-arr? xr) (list-ref (split-by counts (ex-es xr)) i))]
    [(list "record" t args ...)
     (define l (type-layout types t))
     (unless (and (eq? (lay-kind l) 'record) (= (length args) (length (lay-sub l))))
       (efail "form" "record ~s needs one argument per field" t))
     (ex l #f (append* (for/list ([f (lay-sub l)] [a args]) (as-lay (second f) (el a (second f))))))]
    [(list "some" a)
     (unless (and want (eq? (lay-kind want) 'option)) (efail "form" "some needs an option context"))
     (ex want #f (cons 1 (as-lay (lay-sub want) (el a (lay-sub want)))))]
    [(list "none")
     (unless (and want (eq? (lay-kind want) 'option)) (efail "form" "none needs an option context"))
     (ex want #f (cons 0 (map (lambda (w) (klit (first w))) (lay-words (lay-sub want)))))]
    [(list (and op (or "get_or" "patch_or")) o d)
     (define xo (el o))
     (define lo (need xo (if (equal? op "get_or") '(option) '(patch)) op))
     (define p (lay-sub lo))
     (define tag (car (ex-es xo)))
     (ex p #f (for/list ([x (cdr (ex-es xo))] [y (as-lay p (el d p))])
                (list "if" (list "=" tag (if (equal? op "get_or") 1 2)) x y)))]
    [(list "patch_tag" o) (need (el o) '(patch) "patch_tag") (ex #f #f (list (car (ex-es (el o)))))]
    [(list "case" s arms ...)
     (define xs (el s))
     (define l (need xs '(enum option) "case"))
     (define keys (if (eq? (lay-kind l) 'enum) (lay-sub l) '("none" "some")))
     (define (test k) (list "=" (car (ex-es xs)) (if (eq? (lay-kind l) 'enum) (enum-code l k) (if (equal? k "some") 1 0))))
     (define covered (map car arms))
     (unless (and (andmap (lambda (a) (and (list? a) (= 2 (length a)))) arms)
                  (andmap (lambda (k) (or (member k keys) (equal? k "else"))) covered)
                  (pair? arms)
                  (or (not (member "else" covered)) (equal? (last covered) "else"))
                  (or (member "else" covered) (andmap (lambda (k) (member k covered)) keys))
                  (not (check-duplicates covered)))
       (efail "form" "case arms ~s must cover ~s once each, or end in else" covered keys))
     (define bodies (for/list ([a arms]) (el (second a) want)))
     (define rl (for/or ([b bodies]) (ex-lay b)))
     (define wss (for/list ([b bodies]) (as-lay rl b)))
     (ex rl #f (let fold ([as arms] [wss wss])
                 (if (null? (cdr as)) (car wss)
                     (for/list ([x (car wss)] [y (fold (cdr as) (cdr wss))])
                       (if (equal? (caar as) "else") x (list "if" (test (caar as)) x y))))))]
    [(list "enum" t sym)
     (define l (type-layout types t))
     (unless (eq? (lay-kind l) 'enum) (efail "form" "~s is not an enum type" t))
     (ex l #f (list (enum-code l sym)))]
    [(list "lit" t v) (literal types names t v)]
    [_ (ex #f #f (list e))]))

;; A text literal is interned per request as a declared input word (A5, C22): its
;; key is a fresh input, its attributes are constants (codec text-attrs). Other
;; literals are their codec value.
(define interned (make-parameter #f))
(define (literal types names t v)
  (define l (type-layout types t))
  (define (codec-type)
    (case (lay-kind l)
      [(int) (list 'int (first (car (lay-words l))) (second (car (lay-words l))))]
      [(bool date) (lay-kind l)]
      [(datetime timestamp) (list (lay-kind l) (hash-ref (hash-ref (lay-ty l) (lay-kind l)) 'fsp 0))]
      [else (efail "form" "no literal of a ~a type" (lay-kind l))]))
  (cond
    [(eq? (lay-kind l) 'text)
     (define b (hash-ref (lay-ty l) 'text))
     (define a (text-attrs v (string->symbol (hash-ref b 'charset "utf8mb4"))))
     (define port
       (or (for/first ([p (interned)] #:when (equal? (cdr p) (list t v))) (car p))
           (let ([n (format "n~a" (length (interned)))])
             (interned (append (interned) (list (cons n (list t v)))))
             n)))
     (define ws (list (string-append "lit__" port) (tattrs-char-len a) (tattrs-byte-len a) (tattrs-trail-sp a) (tattrs-max-cp a)))
     (unless (for/and ([w (cdr ws)] [b (cdr (lay-words l))]) (<= (first b) w (second b)))
       (efail "form" "text literal ~s does not fit type ~s" v t))
     (ex l #f ws)]
    [else (ex l #f (list (klit (decode-literal (codec-type) v))))]))

;; ---- Specs ----
(define (typed-entries types hs)
  (for/list ([h hs])
    (define t (hash-ref h 'type #f))
    (define l (and t (type-layout types t)))
    ;; kir-sig erases int, bool and enum itself (G2-13); the rest expand here.
    (cons h (and l (not (memq (lay-kind l) '(int bool enum))) l))))
(define (leaves h l)
  (for/list ([s (lay-segs l)]) (string-join (cons (hash-ref h 'name) s) "__")))

(define (elaborate-spec spec)
  (define sg (hash-ref spec 'signature (hasheq)))
  (when (and (hash? sg) (hash-has-key? sg 'wf)) (efail "shape" "signature.wf is the elaborator's key"))
  (when (hash-has-key? spec 'interned) (efail "shape" "interned is the elaborator's key"))
  ;; In every spec, typed or not: a user-written leaf would build a __ name.
  (when (hash? sg)
    (for* ([k '(state input)] [h (let ([hs (hash-ref sg k '())]) (if (list? hs) hs '()))]
           #:when (and (hash? h) (hash-has-key? h 'leaf)))
      (efail "shape" "signature.~a: leaf is the elaborator's key" k)))
  (if (not (hash-has-key? spec 'types))
      spec
      (parameterize ([interned '()])
        (elaborate-typed spec (hash-ref spec 'types) sg))))

(define (elaborate-typed spec types sg)
  (define state (typed-entries types (hash-ref sg 'state)))
  (define inputs (typed-entries types (hash-ref sg 'input)))
  (for ([e state] #:when (cdr e))
    (when (has-text? (cdr e))
      (efail "text-state" "state field ~a holds text: no text in persistent state (A5)" (hash-ref (car e) 'name)))
    (when (has-patch? (cdr e)) (efail "type" "state field ~a holds a patch, which is input only" (hash-ref (car e) 'name)))
    (when (hash-has-key? (car e) 'conserved) (efail "type" "a conserved field must be one int word")))
  (define names
    (for/fold ([h (hash)]) ([e (append state inputs)] [k (in-naturals)])
      (define st? (< k (length state)))
      (define n (hash-ref (car e) 'name))
      (define l (or (cdr e) (and (hash-ref (car e) 'type #f) (type-layout types (hash-ref (car e) 'type)))))
      (hash-set h n (ex l st? (if (cdr e) (leaves (car e) (cdr e)) (list n))))))
  (define nf (length state))
  (define rows
    (for/list ([row (hash-ref spec 'transitions)])
      (unless (and (list? row) (= (length row) (+ 4 nf))) (efail "row" "row ~s needs ~a columns" row (+ 4 nf)))
      (append (list (first row) (plain (elab-expr types names (second row) #f)))
              (append* (for/list ([e state] [c (take (drop row 2) nf)])
                         (define l (hash-ex-lay names (hash-ref (car e) 'name)))
                         (define x (elab-expr types names c l))
                         (unless (ex-arr? x) (efail "row" "column ~s is not a state array" c))
                         (as-lay l x)))
              (drop row (+ 2 nf)))))
  (define (expand e)
    (if (not (cdr e)) (list (car e))
        (for/list ([s (lay-segs (cdr e))] [w (lay-words (cdr e))])
          (define h (hash-set* (hash-remove (car e) 'type) 'min (first w) 'max (second w)))
          (if (null? s) h (hash-set h 'leaf s)))))
  (define wf
    (append
     (for*/list ([e state] #:when (cdr e)
                 [i (in-range (hash-ref (car e) 'len))]
                 [c ((lay-wf (cdr e)) (for/list ([x (leaves (car e) (cdr e))]) (list "get" x i)))])
       c)
     (for*/list ([e inputs] #:when (cdr e) [c ((lay-wf (cdr e)) (leaves (car e) (cdr e)))]) c)))
  (define lits (for/list ([p (interned)]) (hasheq 'name "lit" 'leaf (list (car p)) 'min 0 'max i64-max)))
  (define sg* (hash-set* sg 'state (append-map expand state) 'input (append (append-map expand inputs) lits)))
  (define out (hash-set* spec 'signature (if (null? wf) sg* (hash-set sg* 'wf wf)) 'transitions rows))
  (if (null? (interned)) out
      (hash-set out 'interned (for/list ([p (interned)])
                                (hasheq 'input (string-append "lit__" (car p)) 'type (first (cdr p)) 'text (second (cdr p)))))))
(define (hash-ex-lay names n) (ex-lay (hash-ref names n)))

;; Every type the spec names in its table or its signature, with a K-IR erasure.
(define (spec-erasures spec)
  (define types (hash-ref spec 'types (hasheq)))
  (define sg (hash-ref spec 'signature (hasheq)))
  (define named (for/list ([k (sort (hash-keys types) symbol<?)]) (symbol->string k)))
  (define inline (for/list ([h (append (hash-ref sg 'state '()) (hash-ref sg 'input '()))]
                            #:when (hash? (hash-ref h 'type #f)))
                   (hash-ref h 'type)))
  (for*/list ([t (append named inline)]
              [u (in-value (resolve types t))]
              #:when (memq (ctor u) '(int bool enum date datetime timestamp instant text option patch record))
              [l (in-value (type-layout types t))])
    (erasure (if (string? t) t (format "~s" t)) (lay-words l) (lay-wf l) (lay-enc l) (lay-dec l) (lay-gen l))))

;; ---- Tests (neutral names) ----
(module+ test
  (require rackunit (only-in "diagnostics.rkt" exn:diagnostic-payload)
           (only-in "codec-ref.rkt" date-in-range? datetime-in-range? timestamp-in-range?))
  (current-bitwidth #f)
  (define T
    (hasheq 'Qty (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 1000)
            'Neg (hasheq 'int (hasheq 'bits 16 'signed #t))
            'Big (hasheq 'int (hasheq 'bits 64 'signed #t))
            'Small (hasheq 'newtype "Small" 'of "Qty")
            'Mode (hasheq 'enum '(("idle" "I") ("busy" "B") ("done" "D")) 'storage "string")
            'Code (hasheq 'enum '(("a" 1) ("b" 0) ("c" -1)) 'storage "int")
            'Flag (hasheq 'bool (hasheq 'storage "tinyint01"))
            'Name (hasheq 'text (hasheq 'len 8 'unit "char" 'charset "utf8mb3" 'collation "utf8mb3_general_ci"))
            'Body (hasheq 'text (hasheq 'len 100 'unit "byte" 'charset "utf8mb4" 'collation "utf8mb4_bin"))
            'Tag4 (hasheq 'text (hasheq 'len 4 'unit "char" 'charset "utf8mb3" 'collation "utf8mb3_bin"))
            'Day (hasheq 'date (hasheq))
            'When (hasheq 'datetime (hasheq 'fsp 3))
            'Stamp (hasheq 'timestamp (hasheq 'fsp 0))
            'Now (hasheq 'instant (hasheq))
            'MaybeQty (hasheq 'option "Qty")
            'MaybeBig (hasheq 'option "Big")
            'MaybeNeg (hasheq 'option "Neg")
            'MaybeName (hasheq 'option "Name")
            'Inner (hasheq 'record '(("x" "Qty" "always") ("m" "Mode" "always")))
            'Slot (hasheq 'record (list '("mode" "Mode" "always") '("qty" "Qty" "always")
                                        (list "hold" (hasheq 'option "Qty") "nullable")
                                        (list "in" (hasheq 'option "Inner") "nullable")))
            'Named (hasheq 'record '(("n" "MaybeName" "nullable") ("k" "Code" "omittable")))
            'QtyPatch (hasheq 'patch "Qty")
            'NamePatch (hasheq 'patch "MaybeName")
            'Ops (hasheq 'enum_open '("a" "b"))
            'Money (hasheq 'decimal (hasheq 'p 5 's 1))))
  (define fx '(("begin" "tx") ("journal-append" "tx") ("journal-sync" "tx") ("commit" "tx")))
  (define (tspec state inputs rows #:types [types T])
    (hasheq 'types types
            'signature (hasheq 'state state 'selector (hasheq 'name "op") 'input inputs
                               'output (hasheq 'tag (hasheq 'reject -1)) 'contracts (hasheq 'keep 0))
            'transitions rows))
  (define (field n t [len 2]) (hasheq 'name n 'len len 'diag (string-append n "d") 'type t))
  (define-syntax-rule (rejects expected body)
    (check-exn (lambda (e) (and (exn:diagnostic? e) (equal? (hash-ref (exn:diagnostic-payload e) 'rule) expected)))
               (lambda () body)))

  ;; KM-17 (and every fixture type): kir-erase-check discharges round trip,
  ;; canonical slots and domain inclusion for each type in the table with a K-IR
  ;; erasure (Ops and Money have none and are skipped).
  (define ers (spec-erasures (tspec '() '() '())))
  (check-equal? (length ers) (- (hash-count T) 2))
  (for ([e ers])
    (check-not-exn (lambda () (erase-check e)) (format "KM-17: type ~a discharges kir-erase-check" (erasure-name e))))

  ;; KM-11: enum codes are the declaration index, the codec's (decode-literal).
  (for ([t '("Mode" "Code")])
    (define l (type-layout T t))
    (for ([e (hash-ref (hash-ref T (string->symbol t)) 'enum)])
      (check-equal? (enum-code l (car e)) (decode-literal (cons 'enum (map cadr (hash-ref (hash-ref T (string->symbol t)) 'enum))) (cadr e))
                    (format "KM-11: enum ~a code of ~a = the codec's declaration index" t (car e)))))

  ;; One-word layouts agree with kir-sig's erasure (G2-13) and the codec's ranges.
  (for ([t '("Qty" "Neg" "Big" "Small" "Mode" "Code" "Flag")])
    (define f (car (sig-fields (parse-signature (tspec (list (field "v" t)) '() '())))))
    (check-equal? (lay-words (type-layout T t)) (list (list (sig-field-min f) (sig-field-max f))) t))
  (define (edges t ok?)
    (match-define (list (list lo hi)) (lay-words (type-layout T t)))
    (check-equal? (map ok? (list (sub1 lo) lo hi (add1 hi))) '(#f #t #t #f) t))
  (edges "Day" date-in-range?)
  (edges "When" datetime-in-range?)
  (edges "Stamp" timestamp-in-range?)

  ;; Layouts: leaf segments and words, field-major, record of option of record.
  (check-equal? (lay-segs (type-layout T "Slot"))
                '(("mode") ("qty") ("hold" "tag") ("hold" "val") ("in" "tag") ("in" "val" "x") ("in" "val" "m")))
  (check-equal? (lay-words (type-layout T "MaybeNeg")) '((0 1) (-32768 32767)))
  (check-equal? (lay-segs (type-layout T "Name")) '(("key") ("char_len") ("byte_len") ("trail_sp") ("max_cp")))
  (check-equal? (map second (lay-words (type-layout T "Name"))) (list i64-max 8 24 8 #xFFFF))
  (check-equal? (map second (lay-words (type-layout T "Body"))) (list i64-max 100 100 100 #x10FFFF))
  (check-equal? ((lay-wf (type-layout T "MaybeBig")) '("t" "p"))
                (list (list "if" '("=" "t" 1) #t (list "=" "p" (list "-" (list "-" 0 i64-max) 1)))))

  ;; Elaboration of a typed spec.
  (define s1
    (tspec (list (field "slots" "Slot") (field "seen" (hasheq 'option "Day")) (field "n" "Qty" 1))
           (list (hasheq 'name "idx" 'min 0 'max 1) (hasheq 'name "q" 'type "QtyPatch") (hasheq 'name "who" 'type "Name"))
           (list (list "put" (list "and" (list "=" (list "field" (list "get" "slots" "idx") "mode") (list "enum" "Mode" "idle"))
                                   (list "=" "who" (list "lit" "Name" "admin")) (list "!=" "who" (list "lit" "Name" "admin")))
                       (list "set" "slots" "idx" (list "record" "Slot" (list "enum" "Mode" "busy") (list "patch_or" "q" 0)
                                                       (list "none") (list "some" (list "record" "Inner" 3 (list "enum" "Mode" "done")))))
                       (list "set" "seen" "idx" (list "none"))
                       (list "set" "n" 0 (list "get_or" (list "field" (list "get" "slots" "idx") "hold") 0)) "keep" fx))))
  (define e1 (elaborate-spec s1))
  (define g1 (parse-signature e1))
  (check-equal? (sig-state-names g1) '("slots__mode" "slots__qty" "slots__hold__tag" "slots__hold__val" "slots__in__tag"
                                       "slots__in__val__x" "slots__in__val__m" "seen__tag" "seen__val" "n"))
  (check-equal? (sig-input-names g1) '("idx" "q__tag" "q__val" "who__key" "who__char_len" "who__byte_len" "who__trail_sp"
                                       "who__max_cp" "lit__n0"))
  (check-equal? (map sig-field-diag (sig-fields g1)) '("slotsd__mode" "slotsd__qty" "slotsd__hold__tag" "slotsd__hold__val"
                                                       "slotsd__in__tag" "slotsd__in__val__x" "slotsd__in__val__m"
                                                       "seend__tag" "seend__val" "nd"))
  ;; wf: per state cell (2 option slots x 2 cells), then per input (patch, text).
  (check-equal? (length (sig-wf g1)) (+ 4 2 1 3))
  ;; One interned word for both uses of the literal; its attributes are constants.
  (check-equal? (hash-ref e1 'interned) (list (hasheq 'input "lit__n0" 'type "Name" 'text "admin")))
  (match-define (list _ guard cols ... _ _) (car (hash-ref e1 'transitions)))
  (check-equal? guard '("and" ("=" ("get" "slots__mode" "idx") 0) ("=" "who__key" "lit__n0") ("!=" "who__key" "lit__n0")))
  (check-equal? (length cols) 10)
  (check-equal? (list-ref cols 3) '("set" "slots__hold__val" "idx" 0))
  (check-equal? (list-ref cols 1) '("set" "slots__qty" "idx" ("if" ("=" "q__tag" 2) "q__val" 0)))
  (check-equal? (list-ref cols 8) '("set" "seen__val" "idx" ("-" 0 354285)))
  (check-equal? (elaborate-spec s1) e1)
  ;; The wf kir-verify assumes is the wf kir-erase-check checks: each typed field's
  ;; and input's conjuncts are its type's lay-wf over its leaves (a drift check;
  ;; both come from type-layout).
  (check-equal? (sig-wf g1)
                (append (for*/list ([f '(("slots" "Slot") ("seen" #f))] [i 2]
                                    [c ((lay-wf (type-layout T (or (second f) (hasheq 'option "Day"))))
                                        (for/list ([x (sig-state-names g1)] #:when (string-prefix? x (string-append (first f) "__")))
                                          (list "get" x i)))])
                          c)
                        ((lay-wf (type-layout T "QtyPatch")) '("q__tag" "q__val"))
                        ((lay-wf (type-layout T "Name")) '("who__key" "who__char_len" "who__byte_len" "who__trail_sp" "who__max_cp"))))
  ;; An untyped spec elaborates to itself.
  (define g1-spec (hasheq 'signature (hasheq 'state (list (hasheq 'name "xs" 'len 1 'min 0 'max 1 'diag "x"))) 'transitions '()))
  (check-eq? (elaborate-spec g1-spec) g1-spec)

  ;; KM-18 (A5, C22): text, directly or inside a record or option, may not be
  ;; persistent state. Text inputs are allowed (five words each, above).
  (for ([t (list "Name" "MaybeName" "Named" (hasheq 'record '(("t" "Tag4" "always"))))])
    (rejects "text-state" (elaborate-spec (tspec (list (field "s" t)) '() '())))
    (check-exn #rx"no text in persistent state" (lambda () (elaborate-spec (tspec (list (field "s" t)) '() '())))
               (format "KM-18: a text leaf in persistent state (~s) is rejected" t)))
  ;; Other rejections.
  (rejects "type" (elaborate-spec (tspec (list (field "s" "QtyPatch")) '() '())))
  (rejects "type" (elaborate-spec (tspec (list (hash-set (field "s" "MaybeQty") 'conserved (hasheq 'delta "d"))) '() '())))
  (rejects "type" (elaborate-spec (tspec (list (field "s" (hasheq 'record '(("h" "Qty" "nullable"))))) '() '())))
  (rejects "type" (elaborate-spec (tspec (list (field "s" "Nope")) '() '())))
  (rejects "erasure" (elaborate-spec (tspec (list (field "s" "Money")) '() '())))
  (rejects "shape" (elaborate-spec (tspec (list (hash-set (field "s" "MaybeQty") 'leaf '("x"))) '() '())))
  (rejects "shape" (elaborate-spec (hash-set g1-spec 'interned '())))
  (define (g1-leaf k) (hash-set g1-spec 'signature (hash-set (hash-ref g1-spec 'signature) k
                                                              (list (hasheq 'name "xs" 'leaf '("a") 'len 1 'min 0 'max 1 'diag "x")))))
  (rejects "shape" (elaborate-spec (g1-leaf 'state)))
  (rejects "shape" (elaborate-spec (g1-leaf 'input)))
  (rejects "shape" (elaborate-spec (hash-set g1-spec 'signature (hasheq 'wf '()))))
  (define (row-of guard [col "s"]) (list (list "r" guard col "keep" fx)))
  (define in2 (list (hasheq 'name "a" 'type "Name") (hasheq 'name "b" 'type "Tag4") (hasheq 'name "o" 'type "MaybeQty")
                    (hasheq 'name "m" 'type "Mode")))
  (define st (list (field "s" "MaybeQty")))
  (rejects "collation" (elaborate-spec (tspec st in2 (row-of '("=" "a" "b")))))
  (rejects "form" (elaborate-spec (tspec st in2 (row-of '("<" "a" "a")))))
  (rejects "form" (elaborate-spec (tspec st in2 (row-of '("case" "m" ("idle" #t) ("busy" #f))))))
  (rejects "form" (elaborate-spec (tspec st in2 (row-of '("case" "m" ("idle" #t) ("idle" #f) ("else" #f))))))
  (rejects "form" (elaborate-spec (tspec st in2 (row-of '("=" ("some" 1) "o")))))
  (rejects "form" (elaborate-spec (tspec st in2 (row-of '("=" "a" ("lit" "Name" "far too long"))))))
  (rejects "form" (elaborate-spec (tspec st in2 (row-of #t '("set" "s" 0 "m")))))
  (rejects "type" (elaborate-spec (tspec st in2 (row-of '("=" "m" ("enum" "Mode" "gone"))))))
  (rejects "name" (elaborate-spec (tspec st in2 (row-of '("=" ("get" "s__val" 0) 0)))))
  (check-not-exn (lambda () (elaborate-spec (tspec st in2 (row-of '("case" "m" ("idle" #t) ("else" ("=" "o" ("some" 3)))))))))
  (check-not-exn (lambda () (elaborate-spec (tspec st in2 (row-of '("case" "o" ("some" #t) ("none" #f)))))))
  (rejects "form" (elaborate-spec (tspec st in2 (row-of '("case" "m" ("else" #t) ("idle" #f))))))
  (rejects "form" (elaborate-spec (tspec st in2 (row-of '("case" "m")))))
  ;; Composite equality is value equality: text inside an option, patch or record
  ;; compares by key only (some("abc") = some("ABC ") under general_ci, as bare
  ;; text does), the payload only when present.
  (define in3 (list (hasheq 'name "p" 'type "MaybeName") (hasheq 'name "q" 'type "MaybeName")
                    (hasheq 'name "x" 'type "Named") (hasheq 'name "y" 'type "Named")
                    (hasheq 'name "u" 'type "NamePatch") (hasheq 'name "v" 'type "NamePatch")
                    (hasheq 'name "r" 'type (hasheq 'option "Tag4"))))
  (define (guard-of g) (second (car (hash-ref (elaborate-spec (tspec st in3 (row-of g))) 'transitions))))
  (define opt-eq '("and" ("=" "p__tag" "q__tag") ("if" ("=" "p__tag" 1) ("=" "p__val__key" "q__val__key") #t)))
  (check-equal? (guard-of '("=" "p" "q")) opt-eq)
  (check-equal? (guard-of '("!=" "p" "q")) (list "not" opt-eq))
  (check-equal? (guard-of '("=" "x" "y"))
                '("and" ("and" ("=" "x__n__tag" "y__n__tag") ("if" ("=" "x__n__tag" 1) ("=" "x__n__val__key" "y__n__val__key") #t))
                        ("=" "x__k" "y__k")))
  (check-equal? (guard-of '("=" "u" "v"))
                '("and" ("=" "u__tag" "v__tag")
                        ("if" ("=" "u__tag" 2)
                              ("and" ("=" "u__val__tag" "v__val__tag") ("if" ("=" "u__val__tag" 1) ("=" "u__val__val__key" "v__val__val__key") #t)) #t)))
  (rejects "collation" (elaborate-spec (tspec st in3 (row-of '("=" "p" "r"))))))
