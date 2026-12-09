#lang rosette
;; TEST-ONLY (G1-07). Unit tests of compiler/kir-verify.rkt, with neutral names.
;; They live here rather than in a kir-verify test submodule because they need a
;; rule set, and kir-rules.rkt requires kir-verify.rkt (a load cycle).
;; Never require this module outside a `test` submodule.
(module+ test
  (require rackunit racket/list racket/match json
           "../kir-verify.rkt" "../kir-rules.rkt" "../kir-sig.rkt" "../sequent.rkt"
           "../diagnostics.rkt")
  (current-bitwidth #f)

  (define fx '(("begin" "t") ("journal-append" "t") ("journal-sync" "t") ("commit" "t")))
  (define (signature #:conserved? [conserved? #t]
                     #:contracts [contracts (hasheq 'keep 0 'grow 1 'twice 2 'shrink -1)])
    (hasheq 'state (list (let ([h (hasheq 'name "xs" 'len 2 'min 0 'max 1000 'diag "x")])
                           (if conserved? (hash-set h 'conserved (hasheq 'delta "qty")) h))
                         (hasheq 'name "ys" 'len 2 'min 0 'max 1 'diag "y"))
            'selector (hasheq 'name "op")
            'input (list (hasheq 'name "src") (hasheq 'name "qty"))
            'output (hasheq 'tag (hasheq 'reject -1))
            'contracts contracts))
  (define (spec rows #:contracts [contracts #f])
    (hasheq 'accounts 2 'transitions rows
            'signature (if contracts (signature #:contracts contracts) (signature))))
  (define (spec/no-conserved rows)
    (hasheq 'accounts 2 'transitions rows
            'signature (signature #:conserved? #f #:contracts (hasheq 'keep 0))))

  (define in-range '(("<=" 0 "src") ("<=" "src" 1)))
  (define get-src '("get" "xs" "src"))
  (define (add-to-src e) (list "set" "xs" "src" (list "+" get-src e)))
  (define grow
    (list "grow" `("and" ,@in-range (">" "qty" 0) ("<=" "qty" ("-" 1000 ,get-src)))
          (add-to-src "qty") "ys" "grow" fx))
  (define twice-guard
    `("and" ,@in-range (">" "qty" 0) ("<=" "qty" 500) ("<=" ("+" "qty" "qty") ("-" 1000 ,get-src))))
  (define twice (list "twice" twice-guard (add-to-src '("+" "qty" "qty")) "ys" "twice" fx))
  (define shrink
    (list "shrink" `("and" ,@in-range (">" "qty" 0) ("<=" "qty" ,get-src))
          (list "set" "xs" "src" (list "-" get-src "qty")) "ys" "shrink" fx))
  (define nop (list "nop" #t "xs" "ys" "keep" fx))
  (define dead (list "dead" '(">" 0 ("get" "xs" 0)) "xs" "ys" "keep" fx))

  ;; The diagnostic as the compiler CLI reports it (run-cli --json): its delivery
  ;; escapes Rosette's with-vc, which would otherwise turn a diagnostic raised
  ;; inside an evaluation into an assertion failure. #f when the thunk succeeds.
  (define (diag thunk)
    (define err (open-output-string))
    (let/ec escape
      (parameterize ([current-error-port err] [current-output-port (open-output-string)]
                     [exit-handler (lambda (code) (escape code))]
                     [current-command-line-arguments (vector "--json")])
        (run-cli "core" (lambda () (thunk) (void)))))
    (define text (get-output-string err))
    (and (positive? (string-length text)) (string->jsexpr text)))
  (define (verify-rows rows #:contracts [contracts #f])
    (call-with-values (lambda () (kir-verify (spec rows #:contracts contracts) kir-rules)) list))

  ;; Well-formed: every row verifies; the unreachable one is not live but its
  ;; clause is returned; clauses are (id guard col_xs col_ys) in row order.
  (match-define (list clauses live manifest) (verify-rows (list grow twice shrink nop dead)))
  (check-equal? (map first clauses) '(0 1 2 3 4))
  (check-equal? live '(0 1 2 3))
  (check-equal? (map length clauses) '(4 4 4 4 4))
  (check-equal? (third (first clauses)) (add-to-src "qty"))
  (check-equal? (fourth (first clauses)) "ys")
  ;; I1: the elaborated guard uses binary `and` only.
  (check-equal? (second (second clauses))
                `("and" ("<=" 0 "src") ("and" ("<=" "src" 1) ("and" (">" "qty" 0)
                  ("and" ("<=" "qty" 500) ("<=" ("+" "qty" "qty") ("-" 1000 ,get-src)))))))
  ;; Contracts come from the coefficient table: conservation and inductive-supply
  ;; on every row, total-supply only when k > 0.
  (define (rules-of name) (for/list ([m manifest] #:when (equal? (first m) name)) (second m)))
  (for ([name '("grow" "twice" "shrink" "nop" "dead")])
    (check-equal? (length (filter (lambda (r) (equal? r "conservation")) (rules-of name))) 1 name)
    (check-equal? (length (filter (lambda (r) (equal? r "inductive-supply")) (rules-of name))) 1 name))
  (check-not-false (member "total-supply" (rules-of "grow")))
  (check-not-false (member "total-supply" (rules-of "twice")))
  (check-false (member "total-supply" (rules-of "shrink")))
  (check-false (member "total-supply" (rules-of "nop")))
  ;; The interpreter's obligations are recorded too (index, value, range).
  (check-not-false (member "array-index" (rules-of "grow")))
  (check-not-false (member "signed-range" (rules-of "twice")))
  (check-not-false (member "array-value" (rules-of "shrink")))
  (check-equal? (last manifest) (list "dead" "inductive-supply" (~s "xs")))
  ;; Deterministic.
  (check-equal? (verify-rows (list grow twice shrink nop dead)) (list clauses live manifest))

  ;; Generic Σfield' = Σfield + k·delta: a row adding 2·qty conserves under k = 2
  ;; and violates conservation under k = 1; a row adding qty violates it under k = 2.
  (define (contract-of row c) (list-set row 4 c))
  (define bad1 (diag (lambda () (verify-rows (list (contract-of twice "grow"))))))
  (check-equal? (hash-ref bad1 'rule) "conservation")
  (check-equal? (hash-ref bad1 'stage) "core")
  (check-equal? (hash-ref bad1 'transition) "twice")
  (check-equal? (hash-ref bad1 'expr) (~s (add-to-src '("+" "qty" "qty"))))
  (check-equal? (sort (map symbol->string (hash-keys (hash-ref bad1 'model))) string<?)
                (sort (sig-model-keys (parse-signature (spec '()))) string<?))
  (check-equal? (hash-ref (diag (lambda () (verify-rows (list (contract-of grow "twice"))))) 'rule)
                "conservation")
  (check-equal? (hash-ref (diag (lambda () (verify-rows (list (contract-of shrink "keep"))))) 'rule)
                "conservation")
  ;; The coefficient is what matters, not the contract's name.
  (check-false (diag (lambda () (verify-rows (list (contract-of twice "dbl"))
                                             #:contracts (hasheq 'dbl 2 'keep 0)))))

  ;; No conserved field: no contract obligations at all.
  (define overwrite (list "overwrite" `("and" ,@in-range ("<=" 0 "qty") ("<=" "qty" 1000))
                          '("set" "xs" "src" "qty") "ys" "keep" fx))
  (define-values (nc-clauses nc-live nc-manifest)
    (kir-verify (spec/no-conserved (list overwrite)) kir-rules))
  (check-equal? nc-live '(0))
  (check-false (for/or ([m nc-manifest]) (member (second m) '("conservation" "total-supply" "inductive-supply"))))
  ;; ... while with a conserved field the same row is rejected.
  (check-equal? (hash-ref (diag (lambda () (verify-rows (list overwrite)))) 'rule) "conservation")

  ;; Interpreter obligations still fire, with the signature's diag model.
  (define unbounded (list "twice" (list-set twice-guard 4 '(">" "qty" 0)) (third twice) "ys" "twice" fx))
  (define overflow (diag (lambda () (verify-rows (list unbounded)))))
  (check-equal? (hash-ref overflow 'rule) "signed-range")
  (check-true (> (* 2 (hash-ref (hash-ref overflow 'model) 'qty)) (sub1 (expt 2 63))))
  ;; Field bounds come from the signature (ys max 1).
  (check-equal? (hash-ref (diag (lambda () (verify-rows (list (list "bad" #t "xs" '("set" "ys" 0 2) "keep" fx)))))
                          'rule)
                "array-value")

  ;; A column must be an expression over its own state field.
  (check-regexp-match #rx"not an expression over state field xs"
                      (hash-ref (diag (lambda () (verify-rows (list (list "bad" #t "ys" "ys" "keep" fx))))) 'reason))
  ;; The selector is not in the verification environment.
  (check-not-false (diag (lambda () (verify-rows (list (list "bad" '("=" "op" 0) "xs" "ys" "keep" fx))))))
  ;; A protocol violation is reported by stage "protocol" before the core checks.
  (check-equal? (hash-ref (diag (lambda () (verify-rows (list (list-set nop 5 '(("begin" "t") ("commit" "t")))))))
                          'stage)
                "protocol")
  ;; The signature is required.
  (check-equal? (hash-ref (diag (lambda () (kir-verify (hash-remove (spec (list nop)) 'signature) kir-rules)))
                          'stage)
                "signature")
  ;; G2-07: kir-verify calls the reject-only alias check (compiler/spec-compat.rkt).
  ;; The must-fail control: alias 4 with one state field of len 5 is rejected by
  ;; stage "signature", rule "accounts", although its signature parses.
  (define one-field
    (hasheq 'state (list (hasheq 'name "xs" 'len 5 'min 0 'max 1000 'diag "x"
                                 'conserved (hasheq 'delta "qty")))
            'selector (hasheq 'name "op")
            'input (list (hasheq 'name "src") (hasheq 'name "qty"))
            'output (hasheq 'tag (hasheq 'reject -1))
            'contracts (hasheq 'keep 0)))
  (define one-field-spec (hasheq 'transitions (list (list "nop" #t "xs" "keep" fx)) 'signature one-field))
  (check-not-exn (lambda () (parse-signature (hash-set one-field-spec 'accounts 4))))
  (define alias-bad (diag (lambda () (kir-verify (hash-set one-field-spec 'accounts 4) kir-rules))))
  (check-equal? (hash-ref alias-bad 'stage) "signature")
  (check-equal? (hash-ref alias-bad 'rule) "accounts")
  ;; The alias is optional: absent, or equal to the len, the spec verifies.
  (check-false (diag (lambda () (kir-verify one-field-spec kir-rules))))
  (check-false (diag (lambda () (kir-verify (hash-set one-field-spec 'accounts 5) kir-rules))))
  (check-equal? (call-with-values (lambda () (kir-verify (hash-remove (spec (list grow nop)) 'accounts) kir-rules)) list)
                (call-with-values (lambda () (kir-verify (spec (list grow nop)) kir-rules)) list))
  ;; The rules fail closed outside kir-verify (no signature in scope).
  (check-exn #rx"no signature in scope"
             (lambda () ((make-judgment kir-rules) #t "xs" 8)))

  ;; concrete-tree? (core.rkt's unit tests until G2-04 folded it into kir-verify).
  (let ()
    (define-symbolic n integer?)
    (define-symbolic b boolean?)
    (check-true (concrete-tree? '("and" ("<=" 0 "to") ("set" "xs" 0 ("+" ("get" "xs" 0) 1)))))
    (check-true (concrete-tree? #t))
    (check-true (concrete-tree? '()))
    (check-false (concrete-tree? n))
    (check-false (concrete-tree? (list "+" n 1)))
    (check-false (concrete-tree? (list "and" b #t)))
    (check-false (concrete-tree? (list "+" (if b 1 2) 1)))
    (check-false (concrete-tree? 1.5))
    (check-false (concrete-tree? 'sym))
    (check-false (concrete-tree? (vector 1 2)))))
