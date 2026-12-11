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
;;
;; The Solo5 probe (G2-12; G2-DESIGN F3). The sidecar may also hold
;; {"probe": {"in": Leaves, "out": Leaves, "tag": <int64>}}: one request frame
;; and the reply frame expected for it, by leaf name. Every word not named is 0.
;;   Leaves {<scalar>: <int64>, <state field>: [[<index>, <int64>] ...]}
;;          "in" may name the scalar words (selector and inputs) and state
;;          cells; "out" names state cells only (the reply frame is the state
;;          words, then the tag). An index is 0 .. len-1, so a sparse probe
;;          serves every width of the same spec. "tag" (default 0) is the
;;          reply's tag word.
;; The expected words are data: harness-gen never computes them, so a wrong
;; expected word makes the mock fail. kir_probe.h defines
;;   KIR_PROBE_IN_WORDS, KIR_PROBE_OUT_WORDS   (checked against kir_abi.h by
;;                                              checks/solo5-mock.c)
;;   static const int64_t PROBE_IN[], PROBE_OUT[]   the two whole frames.
;; The command line writes kir_dst.h when the sidecar has `dst` and
;; kir_probe.h when it has `probe`.
(require racket/list racket/match racket/string racket/file json
         "kir-sig.rkt" "residual.rkt" (only-in "lower-c.rkt" lower-c-function))
(provide harness-dst-h harness-probe-h probe-frames dst-reject-prog dst-draws)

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
  (only-keys "harness" harness '(dst) '(probe))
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

;; ---- Solo5 probe (G2-12) ------------------------------------------------

(define (int64? v) (and (exact-integer? v) (<= int64-min v int64-max)))

;; leaves: the "in" or "out" object. frame: sig-in-words or sig-out-words.
;; -> hash from word key (list name index-or-#f) to value.
(define (probe-leaves s where leaves frame)
  (unless (obj? leaves) (fail "~a must be a JSON object" where))
  (define scalars (for/list ([w frame] #:when (and (first w) (not (second w)))) (first w)))
  (for/fold ([acc (hash)]) ([(k v) (in-hash leaves)])
    (define name (symbol->string k))
    (define w (format "~a.~a" where name))
    (define f (findf (lambda (f) (equal? (sig-field-name f) name)) (sig-fields s)))
    (cond
      [f
       (unless (list? v) (fail "~a is a state field: give [[index, value] ...], got ~s" w v))
       (for/fold ([acc acc]) ([cell v])
         (match cell
           [(list (? exact-integer? i) (? int64? x))
            (unless (< -1 i (sig-field-len f))
              (fail "~a index ~a is outside 0..~a" w i (sub1 (sig-field-len f))))
            (when (hash-has-key? acc (list name i)) (fail "~a names cell ~a twice" w i))
            (hash-set acc (list name i) x)]
           [_ (fail "~a cells must be [index, int64 value], got ~s" w cell)]))]
      [(member name scalars)
       (unless (int64? v) (fail "~a must be an int64, got ~s" w v))
       (hash-set acc (list name #f) v)]
      [(member name (append (sig-state-names s) (sig-input-names s)
                            (list (sig-port-name (sig-selector s)))))
       (fail "~a is not a word of this frame (the reply frame has only state words and the tag)" w)]
      [else (fail "~a is not a name of the signature" w)])))

;; -> (values in-words out-words): the whole frames as int64 lists.
(define (probe-frames s probe)
  (only-keys "harness.probe" probe '(in out) '(tag))
  (define tag (hash-ref probe 'tag 0))
  (unless (int64? tag) (fail "harness.probe.tag must be an int64, got ~s" tag))
  (define in (probe-leaves s "harness.probe.in" (hash-ref probe 'in) (sig-in-words s)))
  (define out (probe-leaves s "harness.probe.out" (hash-ref probe 'out) (sig-out-words s)))
  (values (for/list ([w (sig-in-words s)]) (hash-ref in w 0))
          (for/list ([w (sig-out-words s)]) (if (first w) (hash-ref out w 0) tag))))

;; spec, harness: jsexprs. -> the text of kir_probe.h.
(define (harness-probe-h spec harness)
  (define s (parse-signature spec))
  (only-keys "harness" harness '(probe) '(dst))
  (define-values (in out) (probe-frames s (hash-ref harness 'probe)))
  (define (arr name ws)
    (format "static const int64_t ~a[~a] = {~a};" name (length ws)
            (string-join (map c-int64 ws) ", ")))
  (string-append
   (string-join
    (list "/* Generated Solo5 probe (compiler/harness-gen.rkt). DO NOT EDIT. */"
          "#ifndef KIR_PROBE_H"
          "#define KIR_PROBE_H"
          "#include <stdint.h>"
          (format "#define KIR_PROBE_IN_WORDS ~a" (length in))
          (format "#define KIR_PROBE_OUT_WORDS ~a" (length out))
          "/* One request frame and the reply frame expected for it. */"
          (arr "PROBE_IN" in)
          (arr "PROBE_OUT" out)
          "#endif")
    "\n")
   "\n"))

(module+ main
  (define args (vector->list (current-command-line-arguments)))
  (match args
    [(list spec-path harness-path out)
     (define spec (call-with-input-file spec-path read-json))
     (define harness (call-with-input-file harness-path read-json))
     (unless (and (obj? harness) (or (hash-has-key? harness 'dst) (hash-has-key? harness 'probe)))
       (fail "harness has neither dst nor probe"))
     (define dst-text (and (hash-has-key? harness 'dst) (harness-dst-h spec harness)))
     (define probe-text (and (hash-has-key? harness 'probe) (harness-probe-h spec harness)))
     (make-directory* out)
     (when dst-text (display-to-file dst-text (build-path out "kir_dst.h") #:exists 'replace))
     (when probe-text (display-to-file probe-text (build-path out "kir_probe.h") #:exists 'replace))]
    [_ (eprintf "usage: racket compiler/harness-gen.rkt <spec.json> <harness.json> <out-dir>\n")
       (exit 2)]))

(module+ test
  (require rackunit racket/runtime-path
           (only-in "kir-interp.rkt" k-eval k-env) (only-in "kir-dom.rkt" D-conc)
           (only-in "sequent.rkt" term-value) (only-in "residual-eval.rkt" eval-res)
           (only-in "kir-interp.rkt" k-step) (only-in "compiler.rkt" checked-ledger)
           (only-in "../specs/ledger-policy.rkt" rules))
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
  (gen-exn #rx"compares integers" (with-dst 'migration_reject '("=" #t 1)))

  ;; ---- Solo5 probe (G2-12) ----
  ;; kir_dst.h does not depend on the probe block (the dst digest is pinned).
  (check-equal? (harness-dst-h spec harness) (harness-dst-h spec (hash-remove harness 'probe)))
  ;; The shipped probe: deposit 7 into cell 1 of a zero state. In: event=0,
  ;; to=1, amount=7, every other word 0 (state 0-7, event 8, from 9, to 10,
  ;; amount 11). Out: balances[1]=7, every other word and the tag 0.
  (check-equal?
   (harness-probe-h spec harness)
   (string-append
    "/* Generated Solo5 probe (compiler/harness-gen.rkt). DO NOT EDIT. */\n"
    "#ifndef KIR_PROBE_H\n#define KIR_PROBE_H\n#include <stdint.h>\n"
    "#define KIR_PROBE_IN_WORDS 12\n#define KIR_PROBE_OUT_WORDS 9\n"
    "/* One request frame and the reply frame expected for it. */\n"
    "static const int64_t PROBE_IN[12] = {INT64_C(0), INT64_C(0), INT64_C(0), INT64_C(0), "
    "INT64_C(0), INT64_C(0), INT64_C(0), INT64_C(0), INT64_C(0), INT64_C(0), INT64_C(1), INT64_C(7)};\n"
    "static const int64_t PROBE_OUT[9] = {INT64_C(0), INT64_C(7), INT64_C(0), INT64_C(0), "
    "INT64_C(0), INT64_C(0), INT64_C(0), INT64_C(0), INT64_C(0)};\n"
    "#endif\n"))
  (check-equal? (harness-probe-h (call-with-input-file ledger-v2-path read-json) harness)
                (harness-probe-h spec harness))
  (check-equal? (harness-probe-h spec (hash-remove harness 'dst)) (harness-probe-h spec harness))
  ;; The sparse probe follows the spec's width (5 cells: 14 and 11 words).
  (define wide-probe (harness-probe-h (widen spec 5) harness))
  (check-regexp-match #rx"#define KIR_PROBE_IN_WORDS 14\n#define KIR_PROBE_OUT_WORDS 11\n" wide-probe)
  (check-regexp-match
   #px"PROBE_IN\\[14\\] = \\{(INT64_C\\(0\\), ){12}INT64_C\\(1\\), INT64_C\\(7\\)\\};" wide-probe)
  (check-regexp-match
   #px"PROBE_OUT\\[11\\] = \\{INT64_C\\(0\\), INT64_C\\(7\\)(, INT64_C\\(0\\)){9}\\};" wide-probe)
  ;; The probe is data, not computed; here it is cross-checked against K-IR's
  ;; own step (kir-interp under D-conc, over the elaborated ledger clauses).
  (define probe (hash-ref harness 'probe))
  (define (probe-agrees? sp pr)
    (define sg (parse-signature sp))
    (define-values (in out) (probe-frames sg pr))
    (define-values (cells scalars) (split-at in (for/sum ([f (sig-fields sg)]) (sig-field-len f))))
    (define fields (let loop ([fs (sig-fields sg)] [ws cells])
                     (if (null? fs) '()
                         (let-values ([(a b) (split-at ws (sig-field-len (car fs)))]) (cons a (loop (cdr fs) b))))))
    (define r (k-step D-conc sg (checked-ledger sp rules) (k-env sg fields (car scalars) (cdr scalars))))
    (define-values (r-cells r-tail) (split-at r (length (sig-fields sg))))
    (equal? (append (append* r-cells) r-tail) out))
  (check-true (probe-agrees? spec probe))
  ;; (At 5 cells the same sparse probe runs against the real guest in the
  ;; width control, checks/check-abi-width.sh, on a width-spec with its own guards.)
  (check-false (probe-agrees? spec (hash-set probe 'out (hasheq 'balances '((1 8))))) "a wrong word disagrees")
  ;; Every int64 is a valid word; INT64_MIN has no literal.
  (define-values (_i o) (probe-frames s (hasheq 'in (hasheq) 'out (hasheq 'frozen (list (list 3 int64-min))) 'tag -1)))
  (check-equal? o (list 0 0 0 0 0 0 0 int64-min -1))
  (check-regexp-match #rx"\\(-INT64_C\\(9223372036854775807\\) - 1\\)"
                      (harness-probe-h spec (hasheq 'probe (hasheq 'in (hasheq 'amount int64-min) 'out (hasheq)))))
  ;; Fail closed.
  (define (probe-exn rx pr) (check-exn rx (lambda () (harness-probe-h spec (hash-set harness 'probe pr)))))
  (probe-exn #rx"harness.probe has no out" (hasheq 'in (hasheq)))
  (probe-exn #rx"harness.probe has unknown key" (hash-set probe 'expect 1))
  (probe-exn #rx"probe.in.nope is not a name of the signature" (hash-set probe 'in (hasheq 'nope 1)))
  (probe-exn #rx"probe.out.amount is not a word of this frame" (hash-set probe 'out (hasheq 'amount 7)))
  (probe-exn #rx"index 4 is outside 0..3" (hash-set probe 'out (hasheq 'balances '((4 7)))))
  (probe-exn #rx"index -1 is outside" (hash-set probe 'out (hasheq 'balances '((-1 7)))))
  (probe-exn #rx"names cell 1 twice" (hash-set probe 'out (hasheq 'balances '((1 7) (1 7)))))
  (probe-exn #rx"is a state field: give" (hash-set probe 'out (hasheq 'balances 7)))
  (probe-exn #rx"cells must be \\[index, int64 value\\]" (hash-set probe 'out (hasheq 'balances '((1 #t)))))
  (probe-exn #rx"cells must be" (hash-set probe 'out (hasheq 'balances (list (list 1 (add1 int64-max))))))
  (probe-exn #rx"probe.in.to must be an int64" (hash-set probe 'in (hasheq 'to (add1 int64-max))))
  (probe-exn #rx"probe.in.to must be an int64" (hash-set probe 'in (hasheq 'to "1")))
  (probe-exn #rx"probe.tag must be an int64" (hash-set probe 'tag 1.5))
  (probe-exn #rx"harness.probe.in must be a JSON object" (hash-set probe 'in '()))
  (check-exn #rx"harness has no probe" (lambda () (harness-probe-h spec (hash-remove harness 'probe))))
  (check-exn #rx"harness has unknown key" (lambda () (harness-probe-h spec (hash-set harness 'extra 1)))))
