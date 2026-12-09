#lang racket/base
;; DST harness generator (G2-11; G2-DESIGN F2). Untrusted: it emits test-harness
;; code only, and what it emits is checked by the dst check, whose digest must
;; equal checks/golden/dst.digest. It knows no application name: every name
;; comes from the spec's signature (kir-sig.rkt) and the harness sidecar.
;;
;;   racket compiler/harness-gen.rkt <spec.json> <harness.json> <out-dir>
;;
;; writes <out-dir>/kir_dst.h. The sidecar (e.g. specs/ledger.harness.json) is
;; {"dst": {"draws": [Draw ...], "migration_reject": Guard}}:
;;   Draw   {"word": <scalar>, "mod": <n> | {"len": <state field>}, "add": <k>}
;;          one PRNG draw: word = (int64_t)(plat_rand_u64(c) % mod) + add
;;          ("add" defaults to 0; a {"len": f} modulus is f's signature len, so a
;;          wider spec draws over its own cells). Every scalar word (the
;;          selector and the inputs) is drawn exactly once.
;;   Guard  a K-IR guard over the scalar words: binary or n-ary "and",
;;          "=" "!=" ">" "<=", K-IR integer literals (0..INT64_MAX) and scalar
;;          names. Anything else (state words, arithmetic) fails closed.
;;
;; kir_dst.h defines, over an event (the scalar words, ABI order: the input
;; frame's words after the state words):
;;   KIR_DST_IN_WORDS, KIR_DST_EVENT_WORDS   the frame and event word counts
;;                                           (platform_dst.c checks them
;;                                           against kir_abi.h)
;;   static void kir_dst_draw(PlatCtx *c, int64_t *ev)
;;          the draws as SEQUENCED statements in the sidecar's order. The
;;          4fa3461 harness drew in a designated initializer, whose evaluation
;;          order C leaves indeterminately sequenced (C11 6.7.9p23); the
;;          sidecar order is the order the pinned compiler used (source order),
;;          and the dst digest is the only acceptance of that claim.
;;   static int kir_dst_reject(const int64_t *ev)
;;          the migration-reject guard, translated to a residual predicate over
;;          the event words and lowered by lower-c.rkt (kind 'predicate).
;; It needs platform.h (PlatCtx, plat_rand_u64) included first.
(require racket/list racket/match racket/string racket/file json
         "kir-sig.rkt" "residual.rkt" (only-in "lower-c.rkt" lower-c-function))
(provide harness-dst-h dst-reject-prog dst-draws)

(define (fail fmt . args) (error 'harness-gen (apply format fmt args)))

(define (obj? x) (hash? x))
(define (only-keys where h required [optional '()])
  (unless (obj? h) (fail "~a must be a JSON object" where))
  (for ([k required]) (unless (hash-has-key? h k) (fail "~a has no ~a" where k)))
  (for ([k (hash-keys h)])
    (unless (or (memq k required) (memq k optional)) (fail "~a has unknown key ~a" where k))))

;; The event: the scalar words of the input frame, in ABI order.
(define (event-names s) (cons (sig-port-name (sig-selector s)) (sig-input-names s)))

(define (event-index s name)
  (or (index-of (event-names s) name)
      (if (member name (sig-state-names s))
          (fail "~s is a state field; the DST harness reads only the scalar words ~s" name (event-names s))
          (fail "~s is not a scalar word of the signature ~s" name (event-names s)))))

;; -> list of (list index mod add name), in the sidecar's order.
(define (dst-draws s dst)
  (define draws (hash-ref dst 'draws))
  (unless (list? draws) (fail "dst.draws must be an array"))
  (define parsed
    (for/list ([d draws] [i (in-naturals)])
      (define where (format "dst.draws[~a]" i))
      (only-keys where d '(word mod) '(add))
      (define name (hash-ref d 'word))
      (unless (string? name) (fail "~a.word must be a string" where))
      (define mod
        (match (hash-ref d 'mod)
          [(? exact-integer? n) n]
          [(? obj? h)
           (only-keys (format "~a.mod" where) h '(len))
           (define f (findf (lambda (f) (equal? (sig-field-name f) (hash-ref h 'len))) (sig-fields s)))
           (unless f (fail "~a.mod.len ~s is not a state field" where (hash-ref h 'len)))
           (sig-field-len f)]
          [m (fail "~a.mod must be an integer or {\"len\": <state field>}, got ~s" where m)]))
      (define add (hash-ref d 'add 0))
      ;; The cast of a value in [0, mod) to int64 and the addition are defined.
      (unless (<= 1 mod (add1 int64-max)) (fail "~a.mod must be in 1..2^63, got ~s" where mod))
      (unless (and (exact-integer? add) (<= int64-min add) (<= (+ add mod -1) int64-max))
        (fail "~a.add must be an integer with add + mod - 1 in int64, got ~s" where add))
      (list (event-index s name) mod add name)))
  (define names (map fourth parsed))
  (define dup (check-duplicates names))
  (when dup (fail "dst.draws draws ~s more than once" dup))
  (for ([n (event-names s)])
    (unless (member n names) (fail "dst.draws does not draw the scalar word ~s" n)))
  parsed)

;; The guard as a residual predicate over the event words w0 .. w<k-1>.
(define (dst-reject-prog s guard)
  (define params (for/list ([k (in-range (length (event-names s)))])
                   (param (string->symbol (format "w~a" k)) 'i64)))
  (define binds '())
  (define fresh 0)
  (define (emit! t rhs)
    (define x (string->symbol (format "t~a" fresh)))
    (set! fresh (add1 fresh))
    (set! binds (cons (bind (list (param x t)) rhs) binds))
    x)
  ;; -> (values atom sort)
  (define (tr e)
    (match e
      [#t (values (bool #t) 'bool)]
      [(? exact-integer? n)
       (unless (<= 0 n int64-max) (fail "invalid K-IR literal ~a" n))
       (values (i64 n) 'i64)]
      [(? string? x) (values (param-name (list-ref params (event-index s x))) 'i64)]
      [(list "and" a b ...)
       #:when (pair? b)
       (define-values (l ls) (tr a))
       (unless (eq? ls 'bool) (fail "\"and\" takes guards, got ~s" a))
       (define-values (r rs) (tr (if (null? (cdr b)) (car b) (cons "and" b))))
       (unless (eq? rs 'bool) (fail "\"and\" takes guards, got ~s" (car b)))
       (values (emit! 'bool (prim-rhs 'select (list l r (bool #f)))) 'bool)]
      [(list (and op (or "=" "!=" ">" "<=")) a b)
       (define-values (l ls) (tr a))
       (define-values (r rs) (tr b))
       (unless (and (eq? ls 'i64) (eq? rs 'i64)) (fail "~s compares integers, got ~s" op e))
       (values (emit! 'bool (prim-rhs (match op ["=" 'eq] ["!=" 'ne] [">" 'gt] ["<=" 'le]) (list l r)))
               'bool)]
      [_ (fail "unsupported migration_reject form ~s" e)]))
  (define-values (result sort) (tr guard))
  (unless (eq? sort 'bool) (fail "migration_reject must be a guard, got ~s" guard))
  (define names (map param-name params))
  (residual-wf (prog 'dst_reject params (tuple names) 'o0 (block (reverse binds) (list result)))))

(define (c-int64 v)
  (if (= v int64-min) (format "(-INT64_C(~a) - 1)" int64-max) (format "INT64_C(~a)" v)))

;; spec, harness: jsexprs. -> the text of kir_dst.h.
(define (harness-dst-h spec harness)
  (define s (parse-signature spec))
  (only-keys "harness" harness '(dst))
  (define dst (hash-ref harness 'dst))
  (only-keys "harness.dst" dst '(draws migration_reject))
  (define draws (dst-draws s dst))
  (define reject (dst-reject-prog s (hash-ref dst 'migration_reject)))
  (define n-state (for/sum ([f (sig-fields s)]) (sig-field-len f)))
  (define n-event (length (event-names s)))
  (string-append
   (string-join
    (append
     (list "/* Generated DST harness (compiler/harness-gen.rkt). DO NOT EDIT. */"
           "#ifndef KIR_DST_H"
           "#define KIR_DST_H"
           "#include <stdint.h>"
           (format "#define KIR_DST_IN_WORDS ~a" (+ n-state n-event))
           (format "#define KIR_DST_EVENT_WORDS ~a" n-event)
           "/* One event: one PRNG draw per statement, in the sidecar's order. */"
           "static void kir_dst_draw(PlatCtx *c, int64_t *ev) {")
     (for/list ([d draws])
       (match-define (list k mod add name) d)
       (format "  ev[~a] = (int64_t)(plat_rand_u64(c) % UINT64_C(~a))~a; /* ~a */"
               k mod (if (zero? add) "" (format " + ~a" (c-int64 add))) name))
     (list "}"))
    "\n")
   "\n"
   (lower-c-function reject "kir_dst_reject" 'predicate)
   "#endif\n"))

(module+ main
  (define args (vector->list (current-command-line-arguments)))
  (match args
    [(list spec-path harness-path out)
     (define spec (call-with-input-file spec-path read-json))
     (define harness (call-with-input-file harness-path read-json))
     (define text (harness-dst-h spec harness))
     (make-directory* out)
     (display-to-file text (build-path out "kir_dst.h") #:exists 'replace)]
    [_ (eprintf "usage: racket compiler/harness-gen.rkt <spec.json> <harness.json> <out-dir>\n")
       (exit 2)]))

(module+ test
  (require rackunit racket/runtime-path
           (only-in "kir-interp.rkt" k-eval k-env) (only-in "kir-dom.rkt" D-conc)
           (only-in "sequent.rkt" term-value) (only-in "residual-eval.rkt" eval-res))
  (define-runtime-path ledger-path "../specs/ledger.json")
  (define-runtime-path ledger-v2-path "../specs/ledger-v2.json")
  (define-runtime-path harness-path "../specs/ledger.harness.json")
  (define spec (call-with-input-file ledger-path read-json))
  (define harness (call-with-input-file harness-path read-json))
  (define s (parse-signature spec))
  (define (with-dst k v) (hash-set harness 'dst (hash-set (hash-ref harness 'dst) k v)))
  (define draws (hash-ref (hash-ref harness 'dst) 'draws))

  ;; The shipped ledger sidecar: the 4fa3461 draw order e, a, from, to (the
  ;; designated initializer's source order) as statements writing the ABI
  ;; event words event=0 from=1 to=2 amount=3, and the migration predicate.
  (check-equal?
   (harness-dst-h spec harness)
   (string-append
    "/* Generated DST harness (compiler/harness-gen.rkt). DO NOT EDIT. */\n"
    "#ifndef KIR_DST_H\n#define KIR_DST_H\n#include <stdint.h>\n"
    "#define KIR_DST_IN_WORDS 12\n#define KIR_DST_EVENT_WORDS 4\n"
    "/* One event: one PRNG draw per statement, in the sidecar's order. */\n"
    "static void kir_dst_draw(PlatCtx *c, int64_t *ev) {\n"
    "  ev[0] = (int64_t)(plat_rand_u64(c) % UINT64_C(4)); /* event */\n"
    "  ev[3] = (int64_t)(plat_rand_u64(c) % UINT64_C(1000)) + INT64_C(-10); /* amount */\n"
    "  ev[1] = (int64_t)(plat_rand_u64(c) % UINT64_C(4)); /* from */\n"
    "  ev[2] = (int64_t)(plat_rand_u64(c) % UINT64_C(4)); /* to */\n"
    "}\n"
    "static int kir_dst_reject(const int64_t *in) {\n"
    "  const int64_t r_w0 = in[0];\n"
    "  const int64_t r_w3 = in[3];\n"
    "  const int r_t0 = (r_w0 == INT64_C(2));\n"
    "  const int r_t1 = (r_w3 > INT64_C(100));\n"
    "  const int r_t2 = (r_t0 ? r_t1 : 0);\n"
    "  return r_t2;\n"
    "}\n"
    "#endif\n"))
  ;; v1 and v2 share the frame, so one sidecar serves both.
  (check-equal? (harness-dst-h (call-with-input-file ledger-v2-path read-json) harness)
                (harness-dst-h spec harness))
  ;; Deterministic.
  (check-equal? (harness-dst-h spec harness) (harness-dst-h spec harness))

  ;; Draw order is the sidecar's: swapping two draws swaps two statements (the
  ;; must-fail control swaps amount and from; the dst digest then differs).
  (define swapped (with-dst 'draws (list (first draws) (third draws) (second draws) (fourth draws))))
  (check-regexp-match #rx"ev\\[0\\][^\n]*\n  ev\\[1\\][^\n]*\n  ev\\[3\\]" (harness-dst-h spec swapped))

  ;; A {"len": f} modulus follows the spec's width (5 cells: % 5, 14 words).
  (define (widen sp n)
    (hash-set sp 'signature
              (hash-set (hash-ref sp 'signature) 'state
                        (for/list ([f (hash-ref (hash-ref sp 'signature) 'state)]) (hash-set f 'len n)))))
  (define wide (harness-dst-h (widen spec 5) harness))
  (check-regexp-match #rx"#define KIR_DST_IN_WORDS 14\n" wide)
  (check-regexp-match #rx"ev\\[1\\] = \\(int64_t\\)\\(plat_rand_u64\\(c\\) % UINT64_C\\(5\\)\\); /\\* from \\*/" wide)

  ;; The predicate agrees with K-IR's own meaning of the guard (kir-interp under
  ;; D-conc) on a grid of events, including the boundaries 2 and 100.
  (define guard (hash-ref (hash-ref harness 'dst) 'migration_reject))
  (define p (dst-reject-prog s guard))
  (define zeros (for/list ([f (sig-fields s)]) (make-list (sig-field-len f) 0)))
  (for* ([e '(0 1 2 3)] [a '(-10 0 99 100 101 989)] [from '(0 3)] [to '(1 2)])
    (define inputs (for/list ([n (sig-input-names s)])
                     (match n ["from" from] ["to" to] ["amount" a])))
    (define kir (term-value (k-eval D-conc s guard (k-env s zeros e inputs) #t)))
    (define words (list e from to a))
    (check-equal? (eval-res p words) (list kir) (format "event ~s" words))
    (check-equal? kir (and (= e 2) (> a 100))))
  ;; n-ary "and" folds right; "!=" and "<=" translate.
  (define p3 (dst-reject-prog s '("and" ("!=" "event" 0) ("<=" "amount" 5) ("=" "from" "to"))))
  (check-equal? (eval-res p3 '(1 2 2 5)) '(#t))
  (check-equal? (eval-res p3 '(1 2 2 6)) '(#f))
  (check-equal? (eval-res p3 '(0 2 2 5)) '(#f))
  (check-equal? (eval-res p3 '(1 2 3 5)) '(#f))
  (check-equal? (eval-res (dst-reject-prog s #t) '(0 0 0 0)) '(#t))

  ;; Fail closed.
  (define (gen-exn rx h [sp spec]) (check-exn rx (lambda () (harness-dst-h sp h))))
  (gen-exn #rx"does not draw the scalar word \"to\"" (with-dst 'draws (take draws 3)))
  (gen-exn #rx"draws \"from\" more than once" (with-dst 'draws (append draws (list (third draws)))))
  (gen-exn #rx"\"nope\" is not a scalar word"
           (with-dst 'draws (append (take draws 3) (list (hasheq 'word "nope" 'mod 4)))))
  (gen-exn #rx"\"balances\" is a state field"
           (with-dst 'draws (append (take draws 3) (list (hasheq 'word "balances" 'mod 4)))))
  (gen-exn #rx"mod.len \"amount\" is not a state field"
           (with-dst 'draws (append (take draws 3) (list (hasheq 'word "to" 'mod (hasheq 'len "amount"))))))
  (gen-exn #rx"mod must be in 1..2\\^63"
           (with-dst 'draws (append (take draws 3) (list (hasheq 'word "to" 'mod 0)))))
  (gen-exn #rx"add must be an integer"
           (with-dst 'draws (append (take draws 3) (list (hasheq 'word "to" 'mod 4 'add int64-max)))))
  (gen-exn #rx"unknown key"
           (with-dst 'draws (append (take draws 3) (list (hasheq 'word "to" 'mod 4 'scale 2)))))
  (gen-exn #rx"harness.dst has no migration_reject" (hasheq 'dst (hasheq 'draws draws)))
  (gen-exn #rx"harness has unknown key" (hash-set harness 'extra 1))
  (gen-exn #rx"is a state field" (with-dst 'migration_reject '("=" "frozen" 0)))
  (gen-exn #rx"unsupported migration_reject form" (with-dst 'migration_reject '("=" ("get" "balances" 0) 0)))
  (gen-exn #rx"unsupported migration_reject form" (with-dst 'migration_reject '("<" "amount" 0)))
  (gen-exn #rx"invalid K-IR literal" (with-dst 'migration_reject '(">" "amount" -1)))
  (gen-exn #rx"must be a guard" (with-dst 'migration_reject "amount"))
  (gen-exn #rx"compares integers" (with-dst 'migration_reject '("=" #t 1))))
