#lang racket/base
;; C99 lowering of a residual program (G1-DESIGN §8.1). Trusted, app-neutral:
;; it imports only the residual grammar and the shared walker, and knows no
;; signature, field or transition name.
;;
;; Word ABI. Every parameter is an int64 input word, in parameter order:
;;   step       static void <name>(const int64_t *in, int64_t *out)
;;              root result k is stored to out[k]; every result is i64
;;   predicate  static int <name>(const int64_t *in)
;;              exactly one bool root result, returned
;; The function is `static` (DST links a v1 and a v2 translation unit into one
;; binary). Only parameters the body reads are loaded (`const int64_t r_x = in[k];`);
;; with none, `(void)in;` keeps -Wextra quiet.
;;
;; Residual -> C:
;;   variable x        r_x (prefixed, so no residual name can collide with a C
;;                     keyword or with in/out)
;;   (i64 n)           INT64_C(n); INT64_MIN as (-INT64_C(9223372036854775807) - 1)
;;   (bool b)          1 / 0
;;   add sub           const int64_t r_v = (a + b); / (a - b);  no wrapping: TV2
;;                     proved every add/sub node in range under its path condition
;;   eq ne gt le       const int r_v = (a == b); / != / > / <=
;;   select            const T r_v = (c ? a : b);  T from the bind
;;   multi-output if   T r_x1; ... if (c) { B1; r_x1 = a1; ... } else { B2; ... }
;; i64 is int64_t and bool is int. Binds stay in the block that created them,
;; so arithmetic never runs outside its guard. residual-wf runs first; anything
;; outside the grammar fails closed.
(require racket/list racket/match racket/string "residual.rkt" "lower.rkt")
(provide lower-c-function)

(define int64-min (- (expt 2 63)))

(define (c-var x) (string-append "r_" (symbol->string x)))

(define (c-type t)
  (match t ['i64 "int64_t"] ['bool "int"] [_ (error 'lower-c "unknown type ~s" t)]))

(define (c-atom a)
  (match a
    [(i64 n) (if (= n int64-min)
                 "(-INT64_C(9223372036854775807) - 1)"
                 (format "INT64_C(~a)" n))]
    [(bool b) (if b "1" "0")]
    [(? symbol? x) (c-var x)]
    [_ (error 'lower-c "unknown atom ~s" a)]))

(define (c-binop op)
  (match op
    ['add "+"] ['sub "-"] ['eq "=="] ['ne "!="] ['gt ">"] ['le "<="]
    [_ (error 'lower-c "unknown op ~s" op)]))

(define (indent lines) (for/list ([l lines]) (string-append "  " l)))

(define c-lowering
  (lowering
   (lambda (x t op args)
     (define rhs
       (match* (op args)
         [('select (list c a b)) (format "(~a ? ~a : ~a)" (c-atom c) (c-atom a) (c-atom b))]
         [(_ (list a b)) (format "(~a ~a ~a)" (c-atom a) (c-binop op) (c-atom b))]
         [(_ _) (error 'lower-c "bad arity for ~s: ~s" op args)]))
     (list (format "const ~a ~a = ~a;" (c-type t) (c-var x) rhs)))
   (lambda (xs ts c then-lines else-lines)
     (append (for/list ([x xs] [t ts]) (format "~a ~a;" (c-type t) (c-var x)))
             (list (format "if (~a) {" (c-atom c)))
             (indent then-lines)
             (list "} else {")
             (indent else-lines)
             (list "}")))
   ;; dest: an output word lvalue (string) or a join variable (symbol)
   (lambda (dest a) (list (format "~a = ~a;" (if (symbol? dest) (c-var dest) dest) (c-atom a))))))

;; Loads of the parameters the body reads, in parameter order.
(define (param-loads p)
  (define read (names-read (prog-body p)))
  (define loads
    (for/list ([pm (prog-params p)] [k (in-naturals)] #:when (hash-ref read (param-name pm) #f))
      (format "const int64_t ~a = in[~a];" (c-var (param-name pm)) k)))
  (if (null? loads) (list "(void)in;") loads))

;; p: a residual prog. name: the C function name. kind: 'step or 'predicate.
;; -> the C function definition as a string.
(define (lower-c-function p name kind)
  (residual-wf p)
  (unless (and (string? name) (regexp-match? #px"^[a-z][a-z0-9_]*$" name))
    (error 'lower-c "bad C function name ~s" name))
  (for ([pm (prog-params p)])
    (unless (eq? (param-type pm) 'i64)
      (error 'lower-c "parameter ~a is ~a; the word ABI takes int64 words only" (param-name pm) (param-type pm))))
  (define types (prog-types p))
  (define results (block-results (prog-body p)))
  (define (atom-type a)
    (match a [(i64 _) 'i64] [(bool _) 'bool] [(? symbol? x) (hash-ref types x)]))
  (define-values (header body)
    (match kind
      ['step
       (for ([a results] [k (in-naturals)])
         (unless (eq? (atom-type a) 'i64)
           (error 'lower-c "result ~a is ~a; step outputs are int64 words" k (atom-type a))))
       (values (format "static void ~a(const int64_t *in, int64_t *out) {" name)
               (append (param-loads p)
                       (if (null? results) (list "(void)out;") '())
                       (lower-block c-lowering (prog-body p)
                                    (for/list ([k (in-range (length results))]) (format "out[~a]" k)))))]
      ['predicate
       (unless (and (= (length results) 1) (eq? (atom-type (car results)) 'bool))
         (error 'lower-c "a predicate has exactly one bool result"))
       ;; The root block's result is returned directly rather than stored.
       (define b (prog-body p))
       (values (format "static int ~a(const int64_t *in) {" name)
               (append (param-loads p)
                       (lower-block c-lowering (block (block-binds b) '()) '())
                       (list (format "return ~a;" (c-atom (car results))))))]
      [_ (error 'lower-c "unknown function kind ~s" kind)]))
  (string-append (string-join (append (list header) (indent body) (list "}")) "\n") "\n"))

(module+ test
  (require rackunit)
  (define (ty x t) (param x t))
  ;; Every op, a multi-output if with a nested if, both literal kinds, the
  ;; int64 extremes, and an unused parameter (y).
  (define p
    (prog 'step (list (ty 'x 'i64) (ty 'y 'i64) (ty 'e 'i64)) (tuple '(x y e)) (tuple '(o0 o1))
          (block (list (bind (list (ty 'c 'bool)) (prim-rhs 'eq (list 'e (i64 0))))
                       (bind (list (ty 'r 'i64) (ty 't 'i64))
                             (if-rhs 'c
                                     (block (list (bind (list (ty 'g 'bool)) (prim-rhs 'le (list (i64 int64-min) 'x)))
                                                  (bind (list (ty 'h 'bool)) (prim-rhs 'ne (list 'x (i64 9223372036854775807))))
                                                  (bind (list (ty 'm 'i64))
                                                        (if-rhs 'g
                                                                (block (list (bind (list (ty 's 'i64)) (prim-rhs 'sub (list 'x (i64 1))))) '(s))
                                                                (block '() (list (i64 -1))))))
                                            (list 'm (i64 0)))
                                     (block (list (bind (list (ty 'k 'bool)) (prim-rhs 'gt '(x e)))
                                                  (bind (list (ty 'n 'i64)) (prim-rhs 'add '(x e)))
                                                  (bind (list (ty 'q 'i64)) (prim-rhs 'select (list 'k 'n (i64 2)))))
                                            (list 'q (i64 1))))))
                 '(r t))))
  (define text (lower-c-function p "kir_step" 'step))
  (check-equal?
   text
   (string-join
    '("static void kir_step(const int64_t *in, int64_t *out) {"
      "  const int64_t r_x = in[0];"
      "  const int64_t r_e = in[2];"
      "  const int r_c = (r_e == INT64_C(0));"
      "  int64_t r_r;"
      "  int64_t r_t;"
      "  if (r_c) {"
      "    const int r_g = ((-INT64_C(9223372036854775807) - 1) <= r_x);"
      "    const int r_h = (r_x != INT64_C(9223372036854775807));"
      "    int64_t r_m;"
      "    if (r_g) {"
      "      const int64_t r_s = (r_x - INT64_C(1));"
      "      r_m = r_s;"
      "    } else {"
      "      r_m = INT64_C(-1);"
      "    }"
      "    r_r = r_m;"
      "    r_t = INT64_C(0);"
      "  } else {"
      "    const int r_k = (r_x > r_e);"
      "    const int64_t r_n = (r_x + r_e);"
      "    const int64_t r_q = (r_k ? r_n : INT64_C(2));"
      "    r_r = r_q;"
      "    r_t = INT64_C(1);"
      "  }"
      "  out[0] = r_r;"
      "  out[1] = r_t;"
      "}"
      "")
    "\n"))
  ;; Predicate: one bool result returned; residual names that are C keywords or
  ;; the ABI's own names are prefixed.
  (define v
    (prog 'valid (list (ty 'in 'i64) (ty 'int 'i64)) (tuple '(in int)) 'o0
          (block (list (bind (list (ty 'out 'bool)) (prim-rhs 'le (list (i64 0) 'int)))) '(out))))
  (check-equal? (lower-c-function v "kir_valid" 'predicate)
                (string-append "static int kir_valid(const int64_t *in) {\n"
                               "  const int64_t r_int = in[1];\n"
                               "  const int r_out = (INT64_C(0) <= r_int);\n"
                               "  return r_out;\n}\n"))
  ;; No parameter read: (void)in. No result: (void)out.
  (define const-true (prog 'valid (list (ty 'x 'i64)) 'x 'o0 (block '() (list (bool #t)))))
  (check-equal? (lower-c-function const-true "kir_valid" 'predicate)
                "static int kir_valid(const int64_t *in) {\n  (void)in;\n  return 1;\n}\n")
  (check-equal? (lower-c-function (prog 'step (list (ty 'x 'i64)) 'x (tuple '()) (block '() '())) "f" 'step)
                "static void f(const int64_t *in, int64_t *out) {\n  (void)in;\n  (void)out;\n}\n")
  ;; Every generated function is static.
  (check-true (regexp-match? #rx"^static " text))
  ;; Fail closed.
  (check-exn #rx"word ABI takes int64 words only"
             (lambda () (lower-c-function (prog 'f (list (ty 'b 'bool)) 'b 'o0 (block '() '(b))) "f" 'predicate)))
  (check-exn #rx"step outputs are int64 words"
             (lambda () (lower-c-function v "f" 'step)))
  (check-exn #rx"exactly one bool result"
             (lambda () (lower-c-function p "f" 'predicate)))
  (check-exn #rx"bad C function name" (lambda () (lower-c-function p "Kir step" 'step)))
  (check-exn #rx"unknown function kind" (lambda () (lower-c-function p "f" 'main)))
  (check-exn #rx"unknown-op mul"
             (lambda () (lower-c-function (prog 'f (list (ty 'x 'i64)) 'x 'o0
                                                (block (list (bind (list (ty 'm 'i64)) (prim-rhs 'mul '(x x)))) '(m)))
                                          "f" 'step)))
  (check-exn #rx"use-before-def"
             (lambda () (lower-c-function (prog 'f (list (ty 'x 'i64)) 'x 'o0 (block '() '(z))) "f" 'step))))
