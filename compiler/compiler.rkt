#lang rosette
(require json racket/match racket/string racket/file rosette/solver/smt/z3
         "core.rkt" "sequent.rkt" "ledger-rules.rkt" "specialize.rkt"
         "diagnostics.rkt" "protocol-rules.rkt" "vc-scope.rkt")

(current-bitwidth #f)
(current-solver (z3 #:options (hash ':timeout 10000)))

(provide compile-ledger checked-ledger make-judgment ledger-rules)

;; Unified N-account ledger verifier and compiler (1 <= accounts <= 64).
;; A single-account ledger is simply {"accounts": 1, ...}.
(define (checked-ledger spec [extra '()] #:specialize? [specialize? #f])
  (define n (hash-ref spec 'accounts))
  (unless (and (exact-positive-integer? n) (<= n 64))
    (error 'core "invalid account capacity"))
  (define (symbols stem)
    (for/list ([i (in-range n)])
      (constant (string->symbol (format "~a~a" stem i)) integer?)))
  (define bs (symbols "balance"))
  (define fs (symbols "frozen"))
  (define-symbolic* from to amount integer?)
  (define env (hash "balances" (bounded-array bs hi)
                    "frozen" (bounded-array fs 1)
                    "from" from "to" to "amount" amount))
  (define model (for/fold ([m (hash "from" from "to" to "amount" amount)])
                          ([b bs] [f fs] [i (in-naturals)])
                  (hash-set (hash-set m (format "balance~a" i) b)
                            (format "frozen~a" i) f)))
  (define domain (apply && (append (map (lambda (b) (<= 0 b hi)) bs)
                                   (map (lambda (f) (<= 0 f 1)) fs)
                                   (map (lambda (x) (<= lo x hi)) (list from to amount)))))
  (define derive (make-judgment (append extra ledger-rules)))
  (define (checked source sort path)
    (define ast (term-value (with-diagnostics "sequent" "elaborate" (~s source)
                              (fresh-vc (expect (derive path source 128) sort)))))
    (unless (concrete-tree? ast) (error 'core "expected a concrete expression tree"))
    (values ast (term-value (expect (fresh-vc (eval-core ast env path #:check? #t)) sort))))
  (define (field source path limit)
    (define-values (ast arr) (checked source 'array path))
    (for ([v (bounded-array-cells arr)])
      (discharge path (<= 0 v limit) source "array-value"))
    (values ast (bounded-array-cells arr)))
  (define (reachable? guard-ast)
    (not (unsat? (fresh-vc (solve (assert (&& domain (term-value (eval-core guard-ast env)))))))))
  (parameterize ([rule-vars env] [diagnostic-vars model])
    (filter
     (lambda (clause) (reachable? (second clause)))
     (for/list ([row (hash-ref spec 'transitions)] [id (in-naturals)])
       (match-define (list name guard b f contract effects) row)
       (parameterize ([current-transition name])
         (check-protocol effects)
         (with-diagnostics "core" "transition" (~s row)
           (define-values (g enabled?) (checked guard 'bool domain))
           (define path (&& domain enabled?))
           (define-values (nb next) (field b path hi))
           (define-values (nf flags) (field f path 1))
           (define old (apply + bs))
           (define total (apply + next))
           (define expected (match contract
                              ["preserve" old]
                              ["credit" (+ old amount)]
                              ["debit" (- old amount)]))
           (discharge path (= total expected) b "conservation")
           (when (equal? contract "credit")
             (discharge path (<= 0 total hi) b "total-supply"))
           ;; Supply is inductive from zero even though this local proof domain
           ;; also includes independently valid account balances outside reachability.
           (discharge (&& path (<= old hi)) (<= 0 total hi) b "inductive-supply")
           (define (residual ast)
             (define candidate (if specialize? (fresh-vc (drive-array ast env path)) ast))
             (if (equal? candidate ast) ast (validate-array ast candidate env path)))
           (list id g (residual nb) (residual nf))))))))

;; Evaluate all RHSs against the original inputs before mutating the
;; by-value C argument. Apply writes in order, including repeated indices.
(define (emit-success b f id render)
  (define (writes e tail)
    (match e
      ["balances" tail]
      [(list "set" prior i v) (writes prior (cons (list i v) tail))]
      [_ #f]))
  (define edits (writes b '()))
  (define (c e) (render e 'c))
  (if (and edits (pair? edits) (pair? (cdr edits)) (equal? f "frozen"))
      (string-append
       "{\n"
       (apply string-append
              (for/list ([edit edits] [k (in-naturals)])
                (format "    const int64_t i~a = ~a, v~a = ~a;\n"
                        k (c (first edit)) k (c (second edit)))))
       (apply string-append
              (for/list ([edit edits] [k (in-naturals)])
                (format "    balances.cells[i~a] = v~a;\n" k k)))
       (format "    return (LedgerState){balances, frozen, ~a};\n  }\n" id))
      (format "return (LedgerState){~a, ~a, ~a};\n" (c b) (c f) id)))

(define (compile-ledger spec out [extra '()])
  (define clauses (checked-ledger spec extra #:specialize? #t))
  (define n (hash-ref spec 'accounts))
  (define module-name (hash-ref spec 'module "ledger_ref"))
  (unless (regexp-match? #px"^[a-z][a-z0-9_]*$" module-name)
    (error 'core "invalid module name"))
  (make-directory* out)
  (define (emit filename body)
    (display-to-file body (build-path out filename) #:exists 'replace))
  (define (render e target) (render-core e target n))
  (emit "account_capacity.h" (format "#define NUM_ACCOUNTS ~a\n" n))
  (emit "kernel.c"
        (string-append
         (format "#include <stdint.h>\n#define NUM_ACCOUNTS ~a\ntypedef struct { int64_t cells[NUM_ACCOUNTS]; } AccountArray;\ntypedef struct { AccountArray balances, frozen; int64_t tag; } LedgerState;\nstatic inline AccountArray set_cell(AccountArray a, int64_t i, int64_t v) { a.cells[i] = v; return a; }\nLedgerState step(AccountArray balances, AccountArray frozen, int64_t event, int64_t from, int64_t to, int64_t amount) {\n" n)
         (apply string-append
                (for/list ([clause clauses])
                  (match-define (list id g b f) clause)
                  (format "  if (event == ~a && ~a) ~a"
                          id (render g 'c) (emit-success b f id render))))
         "  return (LedgerState){balances, frozen, -1};\n}\n"))
  (emit (string-append module-name ".erl")
        (string-append
         (format "-module(~a).\n-export([step/6]).\n\n" module-name)
         (apply string-append
                (for/list ([clause clauses])
                  (match-define (list id g b f) clause)
                  (define used (flatten (list g b f)))
                  (define (arg name) (if (member name used) (string-titlecase name) "_"))
                  (format "step(~a, ~a, ~a, ~a, ~a, ~a) when ~a ->\n  {~a, ~a, ~a};\n"
                          (arg "balances") (arg "frozen") id (arg "from") (arg "to") (arg "amount")
                          (render g 'erl) (render b 'erl) (render f 'erl) id)))
         "step(Balances, Frozen, _, _, _, _) ->\n  {Balances, Frozen, -1}.\n")))

(define (compile-cli)
  (define-values (input out extra)
    (match (vector->list (current-command-line-arguments))
      [(list input out) (values input out '())]
      [(list input out rules)
       (values input out (dynamic-require (path->complete-path rules) 'rules))]))
  (define spec (call-with-input-file input read-json))
  (unless (hash? spec) (error 'core "ledger spec must be a JSON object with accounts and transitions"))
  (compile-ledger spec out extra))

(module+ main (run-cli "core" compile-cli))

(module+ test
  (require rackunit)
  (define (one-row row) (hasheq 'accounts 1 'transitions (list row)))
  (define ok-effects default-effects)

  (define composed
    (hasheq 'accounts 2 'transitions
            (list (list "transfer"
                        '("and" ("=" "from" 0) ("=" "to" 1)
                          (">" "amount" 0) ("<=" "amount" ("get" "balances" 0))
                          ("<=" "amount" ("-" 9223372036854775807 ("get" "balances" 1))))
                        '("adjust" ("adjust" "balances" "from" "-" "amount") "to" "+" "amount")
                        "frozen" "preserve" ok-effects))))
  (define original (first (checked-ledger composed)))
  (define fused (first (checked-ledger composed #:specialize? #t)))
  (check-not-equal? original fused)
  (check-equal? fused
                (list-set original 2
                          '("set" ("set" "balances" "from" ("-" ("get" "balances" "from") "amount"))
                            "to" ("+" ("get" "balances" "to") "amount"))))

  ;; 1. Single-account ledger (accounts: 1) works natively through the unified N-account kernel
  (check-equal?
   (length (checked-ledger
            (one-row (list "deposit"
                           '("and" ("=" "to" 0) (">" "amount" 0)
                                   ("<=" "amount" ("-" 9223372036854775807 ("get" "balances" 0))))
                           '("set" "balances" 0 ("+" ("get" "balances" 0) "amount"))
                           "frozen" "credit" ok-effects))))
   1)

  ;; 2. Missing overflow guard fails safety
  (check-exn #rx"cannot derive safety"
             (lambda ()
               (checked-ledger
                (one-row (list "deposit"
                               '("and" ("=" "to" 0) (">" "amount" 0))
                               '("set" "balances" 0 ("+" ("get" "balances" 0) "amount"))
                               "frozen" "credit" ok-effects)))))

  ;; 3. Bad guard sort fails typing
  (check-exn #rx"expected bool"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" 1 "balances" "frozen" "preserve" ok-effects)))))

  ;; 4. Unreachable dead transition is filtered out
  (check-equal?
   (length (checked-ledger
            (one-row (list "dead" '(">" 0 ("get" "balances" 0)) "balances" "frozen" "preserve" ok-effects))))
   0)

  ;; 5. Custom rule extension elaborates cleanly through sequent judgment
  (define-rule (positive G recur) (list "positive" x)
    ([predicate <- G (list ">" x 0) 'bool]) => predicate)
  (check-not-exn
   (lambda ()
     (checked-ledger
      (one-row (list "deposit"
                     '("and" ("=" "to" 0) ("positive" "amount")
                             ("<=" "amount" ("-" 9223372036854775807 ("get" "balances" 0))))
                     '("set" "balances" 0 ("+" ("get" "balances" 0) "amount"))
                     "frozen" "credit" ok-effects))
      (list positive))))

  ;; 6. Unchecked custom rule cannot smuggle overflow, wrong sort, ambient assume, or symbolic AST past core
  (define-rule (unchecked G recur) (list "unchecked") ()
    => (term 'int '("-" ("+" ("get" "balances" 0) 1) 1)))
  (check-exn #rx"cannot derive safety"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" #t '("set" "balances" 0 ("unchecked")) "frozen" "preserve" ok-effects))
                (list unchecked))))

  (define-rule (wrong-sort G recur) (list "wrong-sort") () => (term 'bool 7))
  (check-exn #rx"expected bool"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" '("wrong-sort") "balances" "frozen" "preserve" ok-effects))
                (list wrong-sort))))

  (define-rule (ambient G recur) (list "ambient") ()
    => (begin (assume (<= (hash-ref (rule-vars) "amount") 100)) (term 'int "amount")))
  (check-exn #rx"cannot derive safety"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" '(">" "amount" 0)
                               '("set" "balances" 0 ("+" ("ambient") 1))
                               "frozen" "preserve" ok-effects))
                (list ambient))))

  (define-rule (nested-symbolic G recur) (list "nested-symbolic") ()
    => (term 'int (list "+" (if (> (hash-ref (rule-vars) "amount") 0) 1 2) 1)))
  (check-exn #rx"expected a concrete expression tree"
             (lambda ()
               (checked-ledger
                (one-row (list "bad" #t
                               '("set" "balances" 0 ("nested-symbolic"))
                               "frozen" "preserve" ok-effects))
                (list nested-symbolic)))))
