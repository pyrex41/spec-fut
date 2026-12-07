#lang racket/base
;; Compatible worker ABI (G1-DESIGN §8.2, §9.1). Trusted, app-neutral: every
;; name it prints comes from the signature (kir-sig.rkt).
;;
;; The hand-written frames in worker/platform.h keep their field names and word
;; order, and the signature's `wire` names are those field names (a compatibility
;; shim that G1-14 removes):
;;   state word (wire, i)  <->  frame->wire[i]
;;   scalar word (wire)    <->  frame->wire
;; The word order is the signature's (kir-sig sig-in-words / sig-out-words):
;; state fields flattened in signature order, then the selector and the inputs;
;; out: state, then the tag. abi-adapter-c emits three static functions that pack
;; an InputFrame into input words and call the lowered residuals:
;;   static void abi_pack(const InputFrame *i, int64_t *w);
;;   static int abi_valid(const InputFrame *i);                 calls <valid>(w)
;;   static void abi_step(const InputFrame *i, OutputFrame *o); calls <step>(w, r), unpacks r
;; abi-capacity-h emits one `#define <MACRO> <len>` per signature c_aliases entry
;; (the header worker/platform.h includes), so the frame capacity is spec data.
(require racket/list racket/match racket/string "kir-sig.rkt" "residual.rkt")
(provide abi-adapter-c abi-capacity-h)

(define (c-ident who x)
  (unless (and (string? x) (regexp-match? #px"^[a-z][a-z0-9_]*$" x))
    (error 'abi "bad C name for ~a: ~s" who x))
  x)

;; A word (list wire index) as an lvalue/rvalue on the frame pointer f.
(define (frame-word f w)
  (match w
    [(list wire #f) (format "~a->~a" f wire)]
    [(list wire (? exact-nonnegative-integer? i)) (format "~a->~a[~a]" f wire i)]
    [_ (error 'abi "bad word ~s" w)]))

;; s: parsed signature. step, valid: the residual progs. step-name, valid-name:
;; the C names lower-c gave them. Fails closed if the residuals do not have the
;; signature's word counts.
(define (abi-adapter-c s step valid step-name valid-name)
  (define in-words (sig-in-words s))
  (define out-words (sig-out-words s))
  (define n-in (length in-words))
  (define n-out (length out-words))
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
  (for ([w (append in-words out-words)]) (c-ident "wire" (first w)))
  (define (lines . ls) (string-append (string-join (flatten ls) "\n") "\n"))
  (lines
   "static void abi_pack(const InputFrame *i, int64_t *w) {"
   (for/list ([w in-words] [k (in-naturals)]) (format "  w[~a] = ~a;" k (frame-word "i" w)))
   "}"
   "static int abi_valid(const InputFrame *i) {"
   (format "  int64_t w[~a];" n-in)
   "  abi_pack(i, w);"
   (format "  return ~a(w);" valid-name)
   "}"
   "static void abi_step(const InputFrame *i, OutputFrame *o) {"
   (format "  int64_t w[~a];" n-in)
   (format "  int64_t r[~a];" n-out)
   "  abi_pack(i, w);"
   (format "  ~a(w, r);" step-name)
   (for/list ([w out-words] [k (in-naturals)]) (format "  ~a = r[~a];" (frame-word "o" w) k))
   "}"))

(define (abi-capacity-h s)
  (apply string-append
         (for/list ([a (sig-aliases s)])
           (format "#define ~a ~a\n" (car a) (sig-field-len (sig-field-ref s (cdr a)))))))

(module+ test
  (require rackunit)
  (define s
    (parse-signature
     (hasheq 'accounts 2
             'signature
             (hasheq 'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 9 'diag "x" 'wire "p")
                                  (hasheq 'name "ys" 'len 2 'min 0 'max 1 'diag "y" 'wire "q"))
                     'selector (hasheq 'name "op" 'wire "k")
                     'input (list (hasheq 'name "src" 'wire "s"))
                     'output (hasheq 'tag (hasheq 'wire "t" 'reject -1))
                     'contracts (hasheq 'keep 0)
                     'c_aliases (hasheq 'CELLS "ys.len" 'MORE_CELLS "xs.len"))
             'transitions '())))
  (define (ty x) (param x 'i64))
  (define ws '(w0 w1 w2 w3 w4 w5))
  (define step (prog 'step (map ty ws) (tuple ws) (tuple '(o0 o1 o2 o3 o4))
                     (block '() (list 'w0 'w1 'w2 'w3 (i64 -1)))))
  (define valid (prog 'valid (map ty ws) (tuple ws) 'o0 (block '() (list (bool #t)))))
  (check-equal?
   (abi-adapter-c s step valid "kir_step" "kir_valid")
   (string-append
    "static void abi_pack(const InputFrame *i, int64_t *w) {\n"
    "  w[0] = i->p[0];\n  w[1] = i->p[1];\n  w[2] = i->q[0];\n  w[3] = i->q[1];\n"
    "  w[4] = i->k;\n  w[5] = i->s;\n}\n"
    "static int abi_valid(const InputFrame *i) {\n  int64_t w[6];\n  abi_pack(i, w);\n  return kir_valid(w);\n}\n"
    "static void abi_step(const InputFrame *i, OutputFrame *o) {\n  int64_t w[6];\n  int64_t r[5];\n"
    "  abi_pack(i, w);\n  kir_step(w, r);\n"
    "  o->p[0] = r[0];\n  o->p[1] = r[1];\n  o->q[0] = r[2];\n  o->q[1] = r[3];\n  o->t = r[4];\n}\n"))
  ;; Aliases in sorted macro order, each the length of its field.
  (check-equal? (abi-capacity-h s) "#define CELLS 2\n#define MORE_CELLS 2\n")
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
