#lang rosette
;; Value domains for the K-IR interpreter (G1-DESIGN §3.2). Trusted.
;;
;;  D-conc          concrete values; conditions must be concrete booleans; no
;;                  obligations are checked. This is the oracle I(S, d).
;;  D-sym/check     Rosette terms; every obligation is discharged with
;;                  sequent.rkt's `discharge` under the explicit path (I5).
;;  D-sym/no-check  Rosette terms; obligations are dropped (equivalence queries,
;;                  the kir-rules conjunction rule, translation validation).
;;
;; D-sym `if` (I5): a concrete condition runs one branch under the unchanged path.
;; A symbolic condition c runs the then-thunk under path /\ c and the else-thunk
;; under path /\ (not c), both outside any Rosette branch, and merges the two
;; results leaf by leaf with `ite`. The branch results must have the same static
;; shape (lists, kvecs and sorted terms over scalar leaves).
;;
;; sig-domain / sig-model: the proof domain over a signature's cells and ports,
;; and the counterexample model, shared by kir-verify.rkt and kir-tv.rkt.
(require "kir-interp.rkt" "prims.rkt" "sequent.rkt" "kir-sig.rkt")
(provide D-conc D-sym/check D-sym/no-check make-D-sym merge-shape sig-domain sig-model)

(define (conc-if path c then else)
  (unless (and (concrete? c) (boolean? c))
    (error 'kir-dom "D-conc: condition is not a concrete boolean: ~s" c))
  (if c (then path) (else path)))

(define D-conc
  (dom (lambda (v) v)
       (lambda (op . args) (apply prim-apply op args))
       conc-if
       (lambda (path prop source rule) (void))))

;; Leaf-wise ite over two values of the same static shape.
(define (merge-shape c a b)
  (cond [(and (pair? a) (pair? b)) (cons (merge-shape c (car a) (car b)) (merge-shape c (cdr a) (cdr b)))]
        [(and (null? a) (null? b)) '()]
        [(and (kvec? a) (kvec? b))
         (unless (eq? (kvec-field a) (kvec-field b)) (error 'kir-dom "merge: array fields differ"))
         (kvec (kvec-field a) (merge-shape c (kvec-cells a) (kvec-cells b)))]
        [(and (term? a) (term? b))
         (unless (eq? (term-sort a) (term-sort b)) (error 'kir-dom "merge: sorts differ"))
         (term (term-sort a) (merge-shape c (term-value a) (term-value b)))]
        [(or (pair? a) (pair? b) (null? a) (null? b) (kvec? a) (kvec? b) (term? a) (term? b))
         (error 'kir-dom "merge: branch shapes differ: ~s vs ~s" a b)]
        [else (if c a b)]))

(define (sym-if path c then else)
  (cond [(symbolic? c) (merge-shape c (then (&& path c)) (else (&& path (! c))))]
        [(boolean? c) (if c (then path) (else path))]
        [else (error 'kir-dom "D-sym: condition is not a boolean: ~s" c)]))

(define (make-D-sym check?)
  (dom (lambda (v) v)
       (lambda (op . args) (apply prim-apply op args))
       sym-if
       (if check?
           (lambda (path prop source rule) (discharge path (prop) source rule))
           (lambda (path prop source rule) (void)))))

(define D-sym/check (make-D-sym #t))
(define D-sym/no-check (make-D-sym #f))

;; cells: per state field, one value per cell; xs: the values of `ports`. -> every
;; cell within its field's min/max and every value within its port's bounds.
(define (sig-domain s cells ports xs)
  (apply && (append (for*/list ([(f cs) (in-parallel (sig-fields s) cells)] [c cs])
                      (<= (sig-field-min f) c (sig-field-max f)))
                    (for/list ([p ports] [x xs]) (<= (sig-port-min p) x (sig-port-max p))))))
;; The signature's model keys -> the input values, then the cells, in order.
(define (sig-model s cells inputs)
  (for/hash ([key (sig-model-keys s)] [v (append inputs (append* cells))]) (values key v)))

;; ---- Tests (neutral names) ----------------------------------------------------
(module+ test
  (require rackunit "kir-sig.rkt" "diagnostics.rkt" "vc-scope.rkt")
  (current-bitwidth #f)
  (define s
    (parse-signature
     (hasheq 'accounts 2
             'signature
             (hasheq 'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 100 'diag "x")
                                  (hasheq 'name "ys" 'len 2 'min 0 'max 1 'diag "y"))
                     'selector (hasheq 'name "op")
                     'input (list (hasheq 'name "src") (hasheq 'name "qty"))
                     'output (hasheq 'tag (hasheq 'reject -1))
                     'contracts (hasheq 'keep 0))
             'transitions '())))
  (define-symbolic x0 x1 y0 y1 op src qty integer?)
  (define senv (k-env s (list (list x0 x1) (list y0 y1)) op (list src qty)))
  (define domain (&& (<= 0 x0 100) (<= 0 x1 100) (<= 0 y0 1) (<= 0 y1 1)))
  ;; Called outside any with-vc, so a diagnostic propagates as exn:diagnostic
  ;; (inside fresh-vc Rosette would turn it into an assertion failure).
  (define (diag-of thunk)
    (with-handlers ([exn:diagnostic? (lambda (e) (define p (exn:diagnostic-payload e))
                                       (list (hash-ref p 'rule) (hash-ref p 'expr)))])
      (thunk) 'ok))
  (define (checked e path) (k-eval D-sym/check s e senv path))

  ;; I5: the then-thunk sees path /\ c, the else-thunk path /\ not c; the result
  ;; is the ite of the two branch values, with no reliance on the implicit vc.
  (define seen '())
  (define out
    (fresh-vc
     ((dom-if D-sym/check) (<= 0 src) (< src 2)
                           (lambda (p) (set! seen (cons (cons 'then p) seen)) (list src (term 'int 1)))
                           (lambda (p) (set! seen (cons (cons 'else p) seen)) (list 0 (term 'int 2))))))
  (define then-p (cdr (assoc 'then seen)))
  (define else-p (cdr (assoc 'else seen)))
  (check-true (unsat? (verify (assert (equal? then-p (&& (<= 0 src) (< src 2)))))))
  (check-true (unsat? (verify (assert (equal? else-p (&& (<= 0 src) (! (< src 2))))))))
  (check-true (unsat? (verify (assert (equal? (car out) (if (< src 2) src 0))))))
  (check-true (unsat? (verify (assert (equal? (term-value (cadr out)) (if (< src 2) 1 2))))))
  (check-equal? (term-sort (cadr out)) 'int)
  ;; A concrete condition runs only one branch, under the unchanged path.
  (define ran '())
  (check-equal? ((dom-if D-sym/check) 'p #t (lambda (p) (set! ran (cons p ran)) 1)
                                         (lambda (p) (set! ran (cons 'else ran)) 2))
                1)
  (check-equal? ran '(p))
  (check-exn #rx"shapes differ"
             (lambda () ((dom-if D-sym/check) #t (= src 0) (lambda (p) '(1 2)) (lambda (p) 3))))
  (check-exn #rx"not a concrete boolean"
             (lambda () ((dom-if D-conc) #t (= src 0) (lambda (p) 1) (lambda (p) 2))))

  ;; Obligations are discharged under the explicit path only. The right side of a
  ;; binary `and` is checked under path /\ left (core.rkt:45-48).
  (define get-src '("get" "xs" "src"))
  (check-equal? (diag-of (lambda () (checked (list "and" '("<=" 0 "src") (list "and" '("<=" "src" 1) (list "=" get-src 0)))
                                             domain)))
                'ok)
  (check-equal? (diag-of (lambda () (checked (list "and" '("<=" "src" 1) (list "=" get-src 0)) domain)))
                (list "array-index" (~s get-src)))
  (check-equal? (diag-of (lambda () (checked get-src (&& domain (<= 0 src 1))))) 'ok)
  (check-equal? (diag-of (lambda () (checked '("set" "ys" 0 2) domain)))
                (list "array-value" (~s '("set" "ys" 0 2))))
  (check-equal? (diag-of (lambda () (checked '("set" "ys" 0 "qty") (&& domain (<= 0 qty 1))))) 'ok)
  (check-equal? (diag-of (lambda () (checked '("+" ("get" "xs" 0) "qty") domain)))
                (list "signed-range" (~s '("+" ("get" "xs" 0) "qty"))))
  (check-equal? (diag-of (lambda () (checked '("+" ("get" "xs" 0) "qty") (&& domain (<= 0 qty 100))))) 'ok)
  ;; The ambient Rosette vc is not consulted: an `assume` outside does not help.
  (define ambient
    (with-vc vc-true (begin (assume (<= 0 qty 100))
                            (k-eval D-sym/check s '("+" ("get" "xs" 0) "qty") senv domain))))
  (check-true (failed? ambient))
  (check-regexp-match #rx"cannot derive safety for \\(\"\\+\" \\(\"get\" \"xs\" 0\\) \"qty\"\\)"
                      (exn-message (result-value ambient)))
  ;; Without checking, nothing is discharged.
  (check-equal? (diag-of (lambda () (k-eval D-sym/no-check s '("set" "ys" 0 2) senv #t))) 'ok)

  ;; D-conc never forces an obligation.
  (define cenv (k-env s (list '(1 2) '(0 1)) 0 (list 9 5)))
  (check-equal? (kvec-cells (term-value (k-eval D-conc s '("set" "ys" "src" 2) cenv #f))) '(0 1))
  (check-equal? (term-value (k-eval D-conc s (list "+" hi "qty") cenv #f)) (+ hi 5))

  ;; ---- Interpreter forms, dispatch and validity (moved from kir-interp.rkt) ----
  (let ()
    (define s
      (parse-signature
       (hasheq 'accounts 2
               'signature
               (hasheq 'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 100 'diag "x"
                                            'conserved (hasheq 'delta "qty"))
                                    (hasheq 'name "ys" 'len 2 'min 0 'max 1 'diag "y"))
                       'selector (hasheq 'name "op")
                       'input (list (hasheq 'name "src") (hasheq 'name "qty"))
                       'output (hasheq 'tag (hasheq 'reject -1))
                       'contracts (hasheq 'keep 0 'grow 1))
               'transitions '())))
    (define (env xs ys op src qty) (k-env s (list xs ys) op (list src qty)))
    (define (ev e en) (term-value (k-eval D-conc s e en #t)))
    (define e0 (env '(5 7) '(0 1) 0 1 3))

    ;; The nine forms under D-conc.
    (check-equal? (ev #t e0) #t)
    (check-equal? (ev 42 e0) 42)
    (check-equal? (ev "src" e0) 1)
    (check-equal? (kvec-cells (ev "xs" e0)) '(5 7))
    (check-equal? (ev '("get" "xs" "src") e0) 7)
    (check-equal? (ev '("get" "xs" 5) e0) 0) ; out of range reads the default
    (check-equal? (kvec-cells (ev '("set" "xs" "src" 9) e0)) '(5 9))
    (check-equal? (kvec-cells (ev '("set" "xs" 5 9) e0)) '(5 7))
    (check-equal? (ev '("sum" ("set" "xs" 0 1)) e0) 8)
    (check-equal? (ev '("and" ("<=" 0 "src") ("=" ("get" "ys" "src") 1)) e0) #t)
    (check-equal? (ev '("and" (">" 0 "src") ("=" ("get" "ys" "src") 1)) e0) #f)
    (check-equal? (ev '("+" "qty" 2) e0) 5)
    (check-equal? (ev '("-" "qty" 4) e0) -1)
    (check-equal? (map (lambda (op) (ev (list op "src" "qty") e0)) '("=" "!=" ">" "<="))
                  '(#f #t #f #t))
    (check-equal? (ev (list "+" hi 1) e0) (+ hi 1)) ; D-conc arithmetic is unbounded
    ;; G2-14: the literal #f and the `if` form, at every sort; one arm runs.
    (check-equal? (ev #f e0) #f)
    (check-equal? (ev '("if" ("<=" "src" 0) 10 ("+" "qty" 1)) e0) 4)
    (check-equal? (ev '("if" ("=" "src" 1) ("=" "qty" 3) #f) e0) #t)
    (check-equal? (kvec-cells (ev '("if" (">" "qty" 0) ("set" "xs" 0 1) "xs") e0)) '(1 7))
    (check-equal? (ev '("if" #t 1 ("get" "nope" 0)) e0) 1) ; the dead arm is not evaluated
    ;; < >= not or are elaboration only (kir-rules): the interpreter rejects them.
    (for ([e '(("<" 1 2) (">=" 1 2) ("not" #t) ("or" #t #f))])
      (check-exn #rx"unknown K-IR form" (lambda () (ev e e0))))

    ;; Static errors.
    (check-exn #rx"invalid literal -1" (lambda () (ev -1 e0)))
    (check-exn #rx"unknown variable" (lambda () (ev "nope" e0)))
    (check-exn #rx"expected array" (lambda () (ev '("get" "src" 0) e0)))
    (check-exn #rx"expected bool" (lambda () (ev '("and" 1 #t) e0)))
    (check-exn #rx"unknown K-IR form" (lambda () (ev '("*" 1 2) e0)))
    (check-exn #rx"unknown K-IR form" (lambda () (ev '("and" #t #t #t) e0))) ; I1: binary only

    ;; Transitions, dispatch and reject.
    (define clauses
      (list (list 0 '("and" ("<=" 0 "src") ("<=" "src" 1)) '("set" "xs" "src" ("+" ("get" "xs" "src") "qty")) "ys")
            (list 3 '("=" ("get" "ys" "src") 0) "xs" '("set" "ys" "src" 1))))
    (check-equal? (k-step D-conc s clauses e0) '((5 10) (0 1) 0))
    (check-equal? (k-step D-conc s clauses (env '(5 7) '(0 1) 3 0 0)) '((5 7) (1 1) 3))
    (check-equal? (k-step D-conc s clauses (env '(5 7) '(0 1) 3 1 0)) '((5 7) (0 1) -1))
    (check-equal? (k-step D-conc s clauses (env '(5 7) '(0 1) 1 0 0)) '((5 7) (0 1) -1))
    (check-equal? (k-step D-conc s clauses (env '(5 7) '(0 1) 0 2 3)) '((5 7) (0 1) -1))
    (check-exn #rx"one column per state field"
               (lambda () (k-step D-conc s (list (list 0 #t "ys" "xs")) e0)))
    ;; G2-14: an `if` column denotes its arms' field; arms over different fields fail.
    (check-equal? (k-step D-conc s (list (list 0 #t '("if" (">" "qty" 0) ("set" "xs" 0 0) "xs") "ys")) e0)
                  '((0 7) (0 1) 0))
    (check-exn #rx"arms denote different state fields"
               (lambda () (k-step D-conc s (list (list 0 #t '("if" #t "xs" "ys") "ys")) e0)))
    ;; Under D-sym the arms run under path /\ c and path /\ not c: an obligation
    ;; in an arm is discharged under its own path (KM-14 at the interpreter).
    (define get-dyn '("=" ("get" "xs" "src") 0))
    (let ()
      (define-symbolic src2 qty2 integer?)
      (define env2 (env (list 0 0) (list 0 0) 0 src2 qty2))
      (define (chk e) (with-handlers ([exn:diagnostic? (lambda (x) (hash-ref (exn:diagnostic-payload x) 'rule))])
                        (k-eval D-sym/check s e env2 (<= 0 src2)) 'ok))
      (check-equal? (chk (list "if" '(">" "src" 1) #t get-dyn)) 'ok)
      (check-equal? (chk (list "if" '(">" "src" 1) get-dyn #t)) "array-index"))

    ;; Validity of the state against the signature bounds.
    (check-true (k-valid-state D-conc s (env '(0 100) '(0 1) 0 0 0)))
    (check-false (k-valid-state D-conc s (env '(0 101) '(0 1) 0 0 0)))
    (check-false (k-valid-state D-conc s (env '(0 0) '(2 0) 0 0 0)))
    (check-false (k-valid-state D-conc s (env '(-1 0) '(0 0) 0 0 0)))

    ;; The environment builder checks the frame shape.
    (check-exn #rx"has 3 cells" (lambda () (env '(1 2 3) '(0 0) 0 0 0)))
    (check-exn #rx"expected 2 inputs" (lambda () (k-env s (list '(0 0) '(0 0)) 0 '(1))))

    ;; Under D-sym the same code builds terms; k-step equals a hand-written reference.
    (define-symbolic x0 x1 y0 y1 op src qty integer?)
    (define senv (env (list x0 x1) (list y0 y1) op src qty))
    (define sym (k-step D-sym/no-check s clauses senv))
    (define (pick i c a) (if (= src i) a c))
    (define g0 (&& (<= 0 src) (<= src 1)))
    (define ref
      (list (list (if (&& (= op 0) g0) (pick 0 x0 (+ x0 qty)) x0)
                  (if (&& (= op 0) g0) (pick 1 x1 (+ x1 qty)) x1))
            (list (if (&& (= op 3) (! (= op 0)) (= (pick 1 (pick 0 0 y0) y1) 0)) (pick 0 y0 1) y0)
                  (if (&& (= op 3) (! (= op 0)) (= (pick 1 (pick 0 0 y0) y1) 0)) (pick 1 y1 1) y1))
            (cond [(= op 0) (if g0 0 -1)]
                  [(= op 3) (if (= (pick 1 (pick 0 0 y0) y1) 0) 3 -1)]
                  [else -1])))
    (check-true (unsat? (verify (assert (equal? sym ref)))))
    (void)))
