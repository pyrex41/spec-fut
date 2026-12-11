#lang racket/base
;; Flat-word worker ABI (G1-DESIGN §9.2, G1-14). Trusted, app-neutral: every
;; name it prints comes from the signature (kir-sig.rkt), and every number from
;; the signature's word layout (kir-sig sig-in-words / sig-out-words): state
;; fields flattened in signature order, then the selector and the inputs; out:
;; the state words at the same offsets, then the tag.
;;
;; abi-header-h emits the generated header (written as kir_abi.h,
;; which worker/platform.h includes):
;;   ABI_IN_WORDS, ABI_OUT_WORDS, ABI_STATE_WORDS
;;   ABI_<field>_OFF / _LEN / _MIN / _MAX   per state field
;;   ABI_<name>_OFF                         for the selector and every input
;;   ABI_TAG_OFF, ABI_TAG_REJECT            the output tag's word and reject value
;;   ABI_OUT_<name>_OFF, ABI_EFF_<name>_OFF  (G2-16) each O word and E slot word
;;                                          after the tag, only when declared
;;   ABI_STATE(X)                           X(<field>) per state field, in order
;;   typedef struct { int64_t w[ABI_IN_WORDS]; } InputFrame;
;;   typedef struct { int64_t w[ABI_OUT_WORDS]; } OutputFrame;
;; <field> and <name> are the signature names verbatim ([a-z][a-z0-9_]*), so a
;; generated name can never equal one of the fixed upper-case names; a duplicate
;; macro name fails closed anyway. The platforms move frames as ABI_IN_WORDS /
;; ABI_OUT_WORDS words and know nothing else of the spec. The header's only
;; comment has no lower-case word, so no signature name ([a-z]...) can occur in
;; it (the g1-mutants alpha-rename control renames every such token).
;;
;; abi-adapter-c emits the two static functions worker_app.c calls, over the
;; lowered residuals (no packing: a frame is its word array):
;;   static int abi_valid(const InputFrame *i);                 <valid>(i->w)
;;   static void abi_step(const InputFrame *i, OutputFrame *o); <step>(i->w, o->w)
(require racket/list racket/string "kir-sig.rkt" "residual.rkt")
(provide abi-adapter-c abi-header-h)

(define (c-ident who x)
  (unless (and (string? x) (regexp-match? #px"^[a-z][a-z0-9_]*$" x))
    (error 'abi "bad C name for ~a: ~s" who x))
  x)

(define (lines . ls) (string-append (string-join (flatten ls) "\n") "\n"))

;; s: parsed signature. step, valid: the residual progs. step-name, valid-name:
;; the C names lower-c gave them. Fails closed if the residuals do not have the
;; signature's word counts.
(define (abi-adapter-c s step valid step-name valid-name)
  (define n-in (length (sig-in-words s)))
  (define n-out (length (sig-out-words s)))
  (for ([p (list step valid)])
    (residual-wf p)
    (unless (= (length (prog-params p)) n-in)
      (error 'abi "~a takes ~a words; the signature has ~a input words"
             (prog-name p) (length (prog-params p)) n-in)))
  (unless (= (length (block-results (prog-body step))) n-out)
    (error 'abi "~a returns ~a words; the signature has ~a output words"
           (prog-name step) (length (block-results (prog-body step))) n-out))
  (unless (= (length (block-results (prog-body valid))) 1)
    (error 'abi "~a must return one result" (prog-name valid)))
  (c-ident "step" step-name)
  (c-ident "valid" valid-name)
  (lines
   "static int abi_valid(const InputFrame *i) {"
   (format "  return ~a(i->w);" valid-name)
   "}"
   "static void abi_step(const InputFrame *i, OutputFrame *o) {"
   (format "  ~a(i->w, o->w);" step-name)
   "}"))

;; An int64 as a C constant expression of type int64_t (INT64_MIN has no literal).
(define (c-int64 v)
  (if (= v int64-min)
      (format "(-INT64_C(~a) - 1)" int64-max)
      (format "INT64_C(~a)" v)))

;; Offset of the first word named `name` in `words`.
(define (offset-of words name)
  (or (for/first ([w words] [k (in-naturals)] #:when (equal? (first w) name)) k)
      (error 'abi "no word named ~s" name)))

(define (abi-header-h s)
  (define in-words (sig-in-words s))
  (define out-words (sig-out-words s))
  (define n-state (for/sum ([f (sig-fields s)]) (sig-field-len f)))
  (define tag-off (offset-of out-words #f))
  ;; The state words are the first n-state words of both frames, in the same order.
  (unless (and (equal? (take in-words n-state) (take out-words n-state)) (= tag-off n-state))
    (error 'abi "state words are not a common prefix of the input and output frames"))
  (for ([f (sig-fields s)]) (c-ident "state field" (sig-field-name f)))
  (for ([p (append (cons (sig-selector s) (sig-inputs s)) (sig-tail s))]) (c-ident "scalar" (sig-port-name p)))
  (define defs
    (append
     (list (cons "ABI_IN_WORDS" (number->string (length in-words)))
           (cons "ABI_OUT_WORDS" (number->string (length out-words)))
           (cons "ABI_STATE_WORDS" (number->string n-state))
           (cons "ABI_TAG_OFF" (number->string tag-off))
           (cons "ABI_TAG_REJECT" (c-int64 (sig-reject s))))
     (append*
      (for/list ([f (sig-fields s)])
        (define n (sig-field-name f))
        (list (cons (format "ABI_~a_OFF" n) (number->string (offset-of in-words n)))
              (cons (format "ABI_~a_LEN" n) (number->string (sig-field-len f)))
              (cons (format "ABI_~a_MIN" n) (c-int64 (sig-field-min f)))
              (cons (format "ABI_~a_MAX" n) (c-int64 (sig-field-max f))))))
     (for/list ([p (cons (sig-selector s) (sig-inputs s))])
       (cons (format "ABI_~a_OFF" (sig-port-name p)) (number->string (offset-of in-words (sig-port-name p)))))
     (for/list ([p (sig-tail s)] [k (in-naturals)])
       (cons (format "ABI_~a_~a_OFF" (if (< k (length (sig-outputs s))) "OUT" "EFF") (sig-port-name p))
             (number->string (offset-of out-words (sig-port-name p)))))
     (list (cons "ABI_STATE(X)"
                 (string-join (for/list ([f (sig-fields s)]) (format "X(~a)" (sig-field-name f))) " ")))))
  (define macro-names (for/list ([d defs]) (car (regexp-match #px"^[A-Za-z0-9_]+" (car d)))))
  (unless (= (length macro-names) (length (remove-duplicates macro-names)))
    (error 'abi "duplicate generated macro name in ~s" macro-names))
  (lines
   "/* Generated K-IR ABI. DO NOT EDIT. */"
   "#ifndef KIR_ABI_H"
   "#define KIR_ABI_H"
   "#include <stdint.h>"
   (for/list ([d defs]) (format "#define ~a ~a" (car d) (cdr d)))
   "typedef struct { int64_t w[ABI_IN_WORDS]; } InputFrame;"
   "typedef struct { int64_t w[ABI_OUT_WORDS]; } OutputFrame;"
   "#endif"))

(module+ test
  (require rackunit)
  (define s
    (parse-signature
     (hasheq 'accounts 2
             'signature
             (hasheq 'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 9 'diag "x")
                                  (hasheq 'name "ys" 'len 2 'min -3 'max 1 'diag "y"))
                     'selector (hasheq 'name "op")
                     'input (list (hasheq 'name "src"))
                     'output (hasheq 'tag (hasheq 'reject -1))
                     'contracts (hasheq 'keep 0))
             'transitions '())))
  (define (ty x) (param x 'i64))
  (define ws '(w0 w1 w2 w3 w4 w5))
  (define step (prog 'step (map ty ws) (tuple ws) (tuple '(o0 o1 o2 o3 o4))
                     (block '() (list 'w0 'w1 'w2 'w3 (i64 -1)))))
  (define valid (prog 'valid (map ty ws) (tuple ws) 'o0 (block '() (list (bool #t)))))
  (check-equal?
   (abi-adapter-c s step valid "kir_step" "kir_valid")
   (string-append
    "static int abi_valid(const InputFrame *i) {\n  return kir_valid(i->w);\n}\n"
    "static void abi_step(const InputFrame *i, OutputFrame *o) {\n  kir_step(i->w, o->w);\n}\n"))
  ;; The header: counts, per-name offsets in signature word order, bounds, the
  ;; tag, the state X-macro and the flat frames.
  (check-equal?
   (abi-header-h s)
   (string-append
    "/* Generated K-IR ABI. DO NOT EDIT. */\n"
    "#ifndef KIR_ABI_H\n#define KIR_ABI_H\n#include <stdint.h>\n"
    "#define ABI_IN_WORDS 6\n#define ABI_OUT_WORDS 5\n#define ABI_STATE_WORDS 4\n"
    "#define ABI_TAG_OFF 4\n#define ABI_TAG_REJECT INT64_C(-1)\n"
    "#define ABI_xs_OFF 0\n#define ABI_xs_LEN 2\n#define ABI_xs_MIN INT64_C(0)\n#define ABI_xs_MAX INT64_C(9)\n"
    "#define ABI_ys_OFF 2\n#define ABI_ys_LEN 2\n#define ABI_ys_MIN INT64_C(-3)\n#define ABI_ys_MAX INT64_C(1)\n"
    "#define ABI_op_OFF 4\n#define ABI_src_OFF 5\n"
    "#define ABI_STATE(X) X(xs) X(ys)\n"
    "typedef struct { int64_t w[ABI_IN_WORDS]; } InputFrame;\n"
    "typedef struct { int64_t w[ABI_OUT_WORDS]; } OutputFrame;\n"
    "#endif\n"))
  ;; Default int64 bounds print as constant expressions (INT64_MIN has no literal).
  (define s-wide
    (parse-signature
     (hasheq 'accounts 1
             'signature
             (hasheq 'state (list (hasheq 'name "v" 'len 1 'min int64-min 'max int64-max 'diag "v"))
                     'selector (hasheq 'name "k")
                     'input '()
                     'output (hasheq 'tag (hasheq 'reject -9))
                     'contracts (hasheq 'keep 0))
             'transitions '())))
  (define wide (abi-header-h s-wide))
  (check-not-false (regexp-match? #rx"#define ABI_v_MIN \\(-INT64_C\\(9223372036854775807\\) - 1\\)\n" wide))
  (check-not-false (regexp-match? #rx"#define ABI_v_MAX INT64_C\\(9223372036854775807\\)\n" wide))
  (check-not-false (regexp-match? #rx"#define ABI_IN_WORDS 2\n#define ABI_OUT_WORDS 2\n" wide))
  (check-not-false (regexp-match? #rx"#define ABI_TAG_REJECT INT64_C\\(-9\\)\n" wide))
  ;; The header is a function of the signature only (deterministic).
  (check-equal? (abi-header-h s) (abi-header-h s))
  ;; Fail closed on word-count mismatches and bad C names.
  (define short (prog 'step (map ty (cdr ws)) (tuple (cdr ws)) (tuple '(o0)) (block '() '(w1))))
  (check-exn #rx"takes 5 words; the signature has 6"
             (lambda () (abi-adapter-c s short valid "kir_step" "kir_valid")))
  (check-exn #rx"returns 1 words; the signature has 5"
             (lambda () (abi-adapter-c s (prog 'step (map ty ws) (tuple ws) (tuple '(o0)) (block '() '(w0)))
                                       valid "kir_step" "kir_valid")))
  (check-exn #rx"must return one result"
             (lambda () (abi-adapter-c s step (prog 'valid (map ty ws) (tuple ws) (tuple '()) (block '() '()))
                                       "kir_step" "kir_valid")))
  (check-exn #rx"bad C name" (lambda () (abi-adapter-c s step valid "kir step" "kir_valid"))))
