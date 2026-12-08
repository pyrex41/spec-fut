#lang racket/base
;; Binding-time lint for compiler/kir-interp.rkt (G1-DESIGN §3.5, Critic C4 leak 3).
;;
;; The interpreter must never branch in the host on a domain value: under D-pe a
;; D-value is a struct, and every struct is truthy in Racket, so a host `if` on it
;; silently takes the then-arm. This lint reads the module as data and fails if
;;
;;  1. a host if / when / unless (test), cond (clause tests), case (key), or
;;     and / or (any operand) mentions a TAINTED name. Tainted are:
;;       - every `dom-...` name (the domain record and its accessors), k-eval,
;;         k-transition, k-step, k-valid-state, term-value, and the parameter
;;         names env and path;
;;       - any name bound by define / define-values / match-define / let-family /
;;         for-family clauses to an expression that mentions a tainted name;
;;       - any function whose body mentions a tainted name;
;;       - the parameters of a lambda passed as an argument to a call whose head
;;         mentions a tainted name (e.g. the branch thunks of (dom-if D));
;;       - the pattern variables of a match / match* / match-let on a tainted
;;         value;
;;       - the parameter of a locally defined function (define (f p ...) ...)
;;         at the position of a tainted argument in some call of f, and an
;;         optional parameter whose default is tainted;
;;     Names are tracked by spelling, ignoring scope, so the lint over-approximates.
;;     Submodules (module+ / module / module*) are not linted.
;;  2. the module refers to residual.rkt, residual-eval.rkt or kir-pe.rkt anywhere
;;     (the definition must not depend on the residual IR, on its semantics, which
;;     TV1 compares against this interpreter, or on the specializer).
;;
;; It fails closed: a missing or empty file, an unreadable file, or a file with no
;; (define (k-eval ...) ...) is an error.
;;
;; Usage: racket checks/check-kir-lint.rkt [file]   (default compiler/kir-interp.rkt)
(require racket/list racket/match racket/port racket/string racket/runtime-path)
(provide lint-string lint-file (struct-out violation))

(struct violation (line message) #:transparent)

(define seed-names '(k-eval k-transition k-step k-valid-state term-value env path))
(define forbidden-modules '("residual.rkt" "residual-eval.rkt" "kir-pe.rkt"))
(define submodule-heads '(module+ module module*))
(define let-heads '(let let* letrec letrec* let-values let*-values letrec-values))

(define (dom-name? x) (and (symbol? x) (regexp-match? #rx"^dom-" (symbol->string x))))
(define (for-head? x) (and (symbol? x) (regexp-match? #rx"^for(\\*)?(/|$)" (symbol->string x))))

;; Reads every top-level form as syntax, keeping line numbers. A leading #lang
;; line is blanked rather than removed, so line numbers stay true.
(define (read-forms text source)
  (define body
    (if (regexp-match? #rx"^#lang " text)
        (regexp-replace #rx"^#lang [^\n]*" text "")
        text))
  (define in (open-input-string body))
  (port-count-lines! in)
  (let loop ([acc '()])
    (define stx (read-syntax source in))
    (if (eof-object? stx) (reverse acc) (loop (cons stx acc)))))

(define (submodule? d) (and (pair? d) (memq (car d) submodule-heads)))

;; ---- Taint ---------------------------------------------------------------------
(define (mentions? d tainted)
  (cond [(symbol? d) (or (hash-ref tainted d #f) (dom-name? d))]
        [(and (pair? d) (eq? (car d) 'quote)) #f]
        [(pair? d) (or (mentions? (car d) tainted) (mentions? (cdr d) tainted))]
        [else #f]))

;; Symbols bound by a pattern: every symbol except the head of a sub-list
;; (list, list*, cons, struct names ...) and `_`.
(define (pattern-vars p)
  (cond [(symbol? p) (if (eq? p '_) '() (list p))]
        [(and (pair? p) (eq? (car p) 'quote)) '()]
        [(pair? p) (append-map pattern-vars (if (list? p) (cdr p) (list (cdr p))))]
        [else '()]))

(define (binder-vars b)
  (cond [(symbol? b) (list b)]
        [(list? b) (filter symbol? b)]
        [else '()]))

;; A list of [binder expr] clauses, as in let and for forms. For-clause lists
;; may also hold `#:when expr`-style keyword pairs, which bind nothing.
(define (binding-clause? c)
  (and (list? c) (= (length c) 2)
       (or (symbol? (car c)) (and (list? (car c)) (andmap symbol? (car c))))))
(define (binding-list? x)
  (and (list? x)
       (let loop ([x x])
         (cond [(null? x) #t]
               [(keyword? (car x)) (and (pair? (cdr x)) (loop (cddr x)))]
               [(binding-clause? (car x)) (loop (cdr x))]
               [else #f]))))
(define (bindings-of x)
  (let loop ([x x])
    (cond [(null? x) '()]
          [(keyword? (car x)) (loop (cddr x))]
          [else (cons (car x) (loop (cdr x)))])))

;; Positional parameters of every (define (f p ...) ...) by name, in order:
;; each is (cons name default-or-#f); a rest parameter is (cons name 'rest).
;; Keyword arguments are skipped.
(define (formals->params fs)
  (let loop ([fs fs])
    (cond [(symbol? fs) (list (cons fs 'rest))]
          [(null? fs) '()]
          [(not (pair? fs)) '()]
          [(keyword? (car fs)) (loop (if (pair? (cdr fs)) (cddr fs) '()))]
          [(symbol? (car fs)) (cons (cons (car fs) #f) (loop (cdr fs)))]
          [(and (list? (car fs)) (= (length (car fs)) 2) (symbol? (caar fs)))
           (cons (cons (caar fs) (list (cadar fs))) (loop (cdr fs)))]
          [else (loop (cdr fs))])))
(define (collect-functions data)
  (define table (make-hasheq))
  (let walk ([d data])
    (when (pair? d)
      (match d
        [(list* 'define (cons f formals) _) #:when (symbol? f)
         (hash-set! table f (formals->params formals))]
        [_ (void)])
      (when (list? d) (for-each walk d))))
  table)

(define match-heads '(match match*))

;; One pass over a datum; returns the names to add to the tainted set.
(define (taint-pass d tainted functions)
  (define found '())
  (define (add! xs) (set! found (append xs found)))
  (define (m? x) (mentions? x tainted))
  (let walk ([d d])
    (when (and (pair? d) (list? d) (not (submodule? d)) (not (eq? (car d) 'quote)))
      (match d
        [(list 'define (cons f formals) body ...) #:when (symbol? f)
         (when (m? body) (add! (list f)))
         ;; An optional parameter whose default is tainted.
         (for ([p (formals->params formals)])
           (when (and (pair? (cdr p)) (m? (cadr p))) (add! (list (car p)))))]
        [(list 'define x e) #:when (symbol? x)
         (when (m? e) (add! (list x)))]
        [(list (or 'define-values 'match-define) pat e)
         (when (m? e) (add! (pattern-vars pat)))]
        [(list* head name bindings body) #:when (and (memq head let-heads) (symbol? name) (binding-list? bindings))
         (for ([c (bindings-of bindings)]) (when (m? (cadr c)) (add! (binder-vars (car c)))))
         (when (m? body) (add! (list name)))]
        [(list* head bindings body) #:when (and (memq head let-heads) (binding-list? bindings))
         (for ([c (bindings-of bindings)]) (when (m? (cadr c)) (add! (binder-vars (car c)))))]
        [(list* head rest) #:when (for-head? head)
         ;; Leading clause lists: accumulators then iteration clauses (for/fold),
         ;; or iteration clauses only. A clause is tainted by its expression;
         ;; accumulators are also tainted by a tainted body.
         (define clause-lists
           (let take-lists ([r rest] [k 0])
             (if (and (< k 2) (pair? r) (binding-list? (car r)))
                 (cons (car r) (take-lists (cdr r) (add1 k)))
                 '())))
         (define body (drop rest (length clause-lists)))
         (for* ([cl clause-lists] [c (bindings-of cl)])
           (when (m? (cadr c)) (add! (binder-vars (car c)))))
         (when (and (= (length clause-lists) 2) (m? body))
           (for ([c (bindings-of (car clause-lists))]) (add! (binder-vars (car c)))))]
        [(list* head scrutinee clauses) #:when (and (memq head match-heads) (m? scrutinee))
         ;; Every pattern variable of a match on a tainted value.
         (for ([c clauses] #:when (pair? c))
           (add! (if (eq? head 'match*)
                     (if (list? (car c)) (append-map pattern-vars (car c)) '())
                     (pattern-vars (car c)))))]
        [(list 'match-let bindings body ...) #:when (list? bindings)
         (for ([c bindings] #:when (and (list? c) (= (length c) 2)))
           (when (m? (cadr c)) (add! (pattern-vars (car c)))))]
        [(list* head args) #:when (m? head)
         (for ([a args])
           (match a
             [(list* (or 'lambda 'λ) params _) (add! (pattern-vars (cons 'params (if (list? params) params (list params)))))]
             [_ (void)]))]
        [_ (void)])
      ;; A call of a locally defined function taints the parameter at the
      ;; position of each tainted argument (a rest parameter takes the rest).
      (define params (and (symbol? (car d)) (hash-ref functions (car d) #f)))
      (when params
        (for ([a (cdr d)] [i (in-naturals)] #:when (m? a))
          (define fixed (filter (lambda (p) (not (eq? (cdr p) 'rest))) params))
          (define rest (findf (lambda (p) (eq? (cdr p) 'rest)) params))
          (cond [(< i (length fixed)) (add! (list (car (list-ref fixed i))))]
                [rest (add! (list (car rest)))])))
      (for-each walk d)))
  found)

(define (taint-fixpoint data)
  (define functions (collect-functions (filter (lambda (d) (not (submodule? d))) data)))
  (let loop ([tainted (for/hasheq ([s seed-names]) (values s #t))])
    (define new (remove-duplicates (append-map (lambda (d) (taint-pass d tainted functions)) data)))
    (define added (filter (lambda (s) (not (hash-ref tainted s #f))) new))
    (if (null? added) tainted
        (loop (for/fold ([t tainted]) ([s added]) (hash-set t s #t))))))

;; ---- Host-test check -----------------------------------------------------------
(define (stx-line stx) (or (syntax-line stx) 0))

(define (check-tests stx tainted)
  (define out '())
  (define (report! where form test)
    (set! out (cons (violation (stx-line where)
                               (format "host `~a` tests a domain value: ~s" form (syntax->datum test)))
                    out)))
  (define (tainted? s) (mentions? (syntax->datum s) tainted))
  (let walk ([stx stx])
    (define e (syntax-e stx))
    (when (and (list? e) (pair? e))
      (define head (syntax-e (car e)))
      (unless (or (memq head submodule-heads) (eq? head 'quote))
        (case head
          [(if when unless)
           (when (and (pair? (cdr e)) (tainted? (cadr e))) (report! stx head (cadr e)))]
          [(case)
           (when (and (pair? (cdr e)) (tainted? (cadr e))) (report! stx head (cadr e)))]
          [(and or)
           (for ([a (cdr e)]) (when (tainted? a) (report! stx head a)))]
          [(cond)
           (for ([clause (cdr e)])
             (define c (syntax-e clause))
             (when (and (pair? c) (not (eq? (syntax-e (car c)) 'else)) (tainted? (car c)))
               (report! clause head (car c))))]
          [else (void)])
        (for-each walk e))))
  (reverse out))

;; ---- Module-reference check ----------------------------------------------------
(define (string-atoms stx)
  (define e (syntax-e stx))
  (cond [(string? e) (list stx)]
        [(pair? e) (append-map string-atoms (let flat ([e e])
                                              (cond [(pair? e) (cons (car e) (flat (cdr e)))]
                                                    [(null? e) '()]
                                                    [else (list e)])))]
        [(vector? e) (append-map string-atoms (vector->list e))]
        [else '()]))

(define (check-references forms)
  (for*/list ([f forms] [s (string-atoms f)]
              #:when (for/or ([m forbidden-modules])
                       (define str (syntax-e s))
                       (or (string=? str m) (string-suffix? str (string-append "/" m)))))
    (violation (stx-line s) (format "refers to ~s; the interpreter must not depend on it" (syntax-e s)))))

;; ---- Entry points --------------------------------------------------------------
(define (lint-string text [source "<string>"])
  (when (string=? (string-trim text) "") (error 'kir-lint "~a is empty" source))
  (define forms (read-forms text source))
  (define data (map syntax->datum forms))
  (unless (for/or ([d data])
            (match d [(list* 'define (list* 'k-eval _) _) #t] [_ #f]))
    (error 'kir-lint "~a has no (define (k-eval ...) ...); refusing to pass vacuously" source))
  (define tainted (taint-fixpoint data))
  (append (append-map (lambda (f) (if (submodule? (syntax->datum f)) '() (check-tests f tainted))) forms)
          (check-references forms)))

(define (lint-file path)
  (unless (file-exists? path) (error 'kir-lint "missing file ~a" path))
  (lint-string (call-with-input-file path port->string) (if (path? path) (path->string path) path)))

(define-runtime-path default-target "../compiler/kir-interp.rkt")

(module+ main
  (define target
    (match (current-command-line-arguments)
      [(vector) default-target]
      [(vector p) p]
      [_ (eprintf "usage: racket checks/check-kir-lint.rkt [file]\n") (exit 2)]))
  (define vs (lint-file target))
  (for ([v vs]) (eprintf "kir-lint: ~a:~a: ~a\n" target (violation-line v) (violation-message v)))
  (if (null? vs)
      (printf "kir-lint: PASS ~a\n" target)
      (exit 1)))

(module+ test
  (require rackunit)
  ;; The real interpreter is clean.
  (define real (call-with-input-file default-target port->string))
  (check-equal? (lint-file default-target) '())

  (define head "#lang rosette\n(define (k-eval D s expr env path) ((dom-lit D) 1))\n")
  (define (lint body) (lint-string (string-append head body)))
  (define (flags? body) (pair? (lint body)))
  ;; Clean code: static tests on names, AST and lengths.
  (check-equal? (lint "(define (g s x) (if (equal? x \"a\") 1 2))\n(define (h e) (match e [(list a b) (when (pair? a) b)]))\n") '())
  ;; Direct host test on k-eval / term-value / a dom- accessor.
  (check-true (flags? "(define (lint-canary D s e env p) (if (k-eval D s e env p) 1 2))\n"))
  (check-true (flags? "(define (f D t) (when (term-value t) 1))\n"))
  (check-true (flags? "(define (f D x) (unless ((dom-prim D) 'eq x 0) 1))\n"))
  ;; Taint through define, let, match-define, for clauses and helper functions.
  (check-true (flags? "(define (f D x) (define v ((dom-prim D) 'eq x 0)) (if v 1 2))\n"))
  (check-true (flags? "(define (f D x) (let ([v ((dom-prim D) 'eq x 0)]) (cond [v 1] [else 2])))\n"))
  (check-true (flags? "(define (f D t) (match-define (list a b) (term-value t)) (and a b))\n"))
  (check-true (flags? "(define (f D xs) (for/list ([c ((dom-lit D) xs)]) (or c 0)))\n"))
  (check-true (flags? "(define (helper D x) ((dom-lit D) x))\n(define (f D) (case (helper D 1) [(1) 'a] [else 'b]))\n"))
  ;; Branch thunk parameters of (dom-if D) are paths: no host test on them.
  (check-true (flags? "(define (f D c) ((dom-if D) #t c (lambda (p) (if p 1 2)) (lambda (q) 0)))\n"))
  ;; Pattern variables of a match on a domain value.
  (check-true (flags? "(define (f D s e env p) (match (k-eval D s e env p) [(term _ v) (if v 1 2)]))\n"))
  (check-true (flags? "(define (f D t) (match-let ([(list a b) (term-value t)]) (when a b)))\n"))
  (check-equal? (lint "(define (f e) (match e [(list a b) (if a 1 2)]))\n") '())
  ;; Parameters of a local helper called with a domain value.
  (check-true (flags? "(define (truthy x) (if x 1 2))\n(define (f D) (truthy ((dom-lit D) 1)))\n"))
  (check-true (flags? "(define (g y . more) (when (car more) 1))\n(define (f D) (g 0 1 ((dom-lit D) 1)))\n"))
  (check-true (flags? "(define (h D [w path]) (unless w 1))\n"))
  (check-equal? (lint "(define (truthy x) (if x 1 2))\n(define (f D) (truthy 3))\n") '())
  ;; The env and path parameters are domain-valued.
  (check-true (flags? "(define (f env x) (if (hash-ref env x) 1 2))\n"))
  ;; The canary from the must-fail control (b), appended to the real interpreter.
  (define canary "\n(define (lint-canary D s e env p) (if (k-eval D s e env p) 1 2))\n")
  (check-true (pair? (lint-string (string-append real canary))))
  (check-equal? (map violation-line (lint-string (string-append real canary)))
                (list (+ 2 (length (regexp-split #rx"\n" real)) -1)))
  ;; Forbidden module references, in any require form.
  (check-true (flags? "(require \"residual.rkt\")\n"))
  (check-true (flags? "(require (only-in \"../compiler/kir-pe.rkt\" specialize))\n"))
  (check-true (flags? "(require (prefix-in r: \"residual.rkt\"))\n"))
  (check-true (flags? "(require \"residual-eval.rkt\")\n"))
  (check-true (flags? "(require (prefix-in r: \"residual-eval.rkt\"))\n"))
  (check-true (flags? "(require (only-in \"../compiler/residual-eval.rkt\" eval-res))\n"))
  (check-equal? (lint "(require \"not-residual.rkt\")\n") '())
  ;; Submodules are not linted for host tests.
  (check-equal? (lint "(module+ test (when (k-eval 1 2 3 4 5) 1))\n") '())
  ;; Fail closed.
  (check-exn #rx"no \\(define \\(k-eval" (lambda () (lint-string "#lang rosette\n(define x 1)\n")))
  (check-exn #rx"is empty" (lambda () (lint-string "  \n")))
  (check-exn #rx"missing file" (lambda () (lint-file "/nonexistent/kir-interp.rkt"))))
