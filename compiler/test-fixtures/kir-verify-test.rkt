#lang rosette
;; TEST-ONLY (G1-07). Unit tests of compiler/kir-verify.rkt, with neutral names.
;; They live here rather than in a kir-verify test submodule because they need a
;; rule set, and kir-rules.rkt requires kir-verify.rkt (a load cycle).
;; Never require this module outside a `test` submodule.
(module+ test
  (require rackunit racket/list racket/match racket/string json
           "../kir-verify.rkt" "../kir-rules.rkt" "../kir-sig.rkt" "../sequent.rkt"
           "../diagnostics.rkt" (only-in "../kir-compile.rkt" kir-compile compiled-tv compiled-erl compiled-kernel))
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

  ;; ---- G2-14: the `if` form and the derived operators ---------------------------
  ;; < >= not or elaborate onto > <= if (kir-rules); only `if` (and #f) reach the
  ;; interpreter.
  (define (verify-nc rows)
    (call-with-values (lambda () (kir-verify (spec/no-conserved rows) kir-rules)) list))
  (define derived-row
    (list "derived" '("and" ("<=" 0 "src") ("<" "src" 2) (">=" "qty" 0) ("not" ("=" "qty" 7))
                      ("or" ("=" "qty" 1) ("=" "qty" 2) ("<=" "qty" 1000)))
          '("set" "xs" "src" "qty") "ys" "keep" fx))
  (match-define (list d-clauses d-live _) (verify-nc (list derived-row)))
  (check-equal? d-live '(0))
  (check-equal? (second (first d-clauses))
                '("and" ("<=" 0 "src") ("and" (">" 2 "src") ("and" ("<=" 0 "qty")
                  ("and" ("if" ("=" "qty" 7) #f #t)
                         ("if" ("=" "qty" 1) #t ("if" ("=" "qty" 2) #t ("<=" "qty" 1000))))))))
  ;; KM-14: `or` is lazy. Its right operand reads xs[src], which is in range only
  ;; when the left operand (src > 1) is false; the dead arm's obligation must not
  ;; fire. With strict arms the array-index obligation fails.
  (define lazy-row
    (list "lazy" '("and" ("<=" 0 "src") ("or" (">" "src" 1) ("=" ("get" "xs" "src") 0))) "xs" "ys" "keep" fx))
  (check-false (diag (lambda () (verify-rows (list lazy-row))))
               "KM-14: or's dead arm is path-guarded (if evaluates its arms lazily)")
  ;; ... and an arm's obligation still fires on its own live path.
  (define live-arm (list "live" '("and" ("<=" 0 "src") ("if" (">" "src" 1) ("=" ("get" "xs" "src") 0) #t))
                         "xs" "ys" "keep" fx))
  (check-equal? (hash-ref (diag (lambda () (verify-rows (list live-arm)))) 'rule) "array-index")
  ;; `if` at int sort (a set value) and at array sort (a whole column).
  (define int-if (list "clamp" `("and" ,@in-range ("<=" 0 "qty"))
                       '("set" "xs" "src" ("if" (">" "qty" 1000) 1000 "qty")) "ys" "keep" fx))
  (define col-if (list "maybe" `("and" ,@in-range ("<=" 0 "qty"))
                       '("if" ("<=" "qty" 1000) ("set" "xs" "src" ("-" 1000 "qty")) "xs") '("if" ("=" "qty" 0) ("set" "ys" "src" 1) "ys")
                       "keep" fx))
  (match-define (list i-clauses i-live _) (verify-nc (list int-if col-if)))
  (check-equal? i-live '(0 1))
  (check-equal? (third (second i-clauses)) '("if" ("<=" "qty" 1000) ("set" "xs" "src" ("-" 1000 "qty")) "xs"))
  ;; Without its condition the int-sorted arm breaks the field bound.
  (check-equal? (hash-ref (diag (lambda () (verify-nc (list (list-set int-if 2 '("set" "xs" "src" ("if" (">" "qty" 2000) 1000 "qty"))))))) 'rule)
                "array-value")
  ;; Arms of different sorts are rejected by the elaborator, even under a
  ;; constant condition (D-conc would run one arm only).
  (check-not-false (diag (lambda () (verify-nc (list (list "mixed" '("=" ("if" #t 1 ("=" 0 0)) 1) "xs" "ys" "keep" fx))))))
  ;; Column arms over different state fields are rejected.
  (check-not-false (diag (lambda () (verify-nc (list (list "cross" #t '("if" ("=" "qty" 0) "xs" "ys") "ys" "keep" fx))))))
  ;; End to end: the rows compile (TV1, TV2, lowering to C and Erlang) with the
  ;; frozen lowering set.
  (define c (kir-compile (hash-set (spec/no-conserved (list derived-row lazy-row int-if col-if)) 'module "g2_14_if")
                         "g2_14_if"))
  (check-equal? (hash-ref (compiled-tv c) 'step) "unsat")
  (check-true (> (hash-ref (compiled-tv c) 'residual_range_nodes) 0) "TV2 proves the sub inside an if arm")
  (check-true (string-contains? (compiled-erl c) "-module(g2_14_if)."))
  (check-true (string-contains? (compiled-kernel c) "kir_step")))
;; concrete-tree? is unit-tested in kir-verify.rkt's own test submodule.

;; ---- G2-15: typed specs (erasure, wf_T, KM-12, KM-18) ----
(module+ test
  (require (only-in "../kir-compile.rkt" compiled-kir) (only-in "../kir-interp.rkt" k-valid-state k-env)
           (only-in "../kir-dom.rkt" D-conc))
  (define ttypes (hasheq 'Qty (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 1000)
                         'MaybeQty (hasheq 'option "Qty")
                         'Name (hasheq 'text (hasheq 'len 8 'unit "char" 'charset "utf8mb3" 'collation "utf8mb3_general_ci"))))
  (define (tspec rows #:state [xs-type "MaybeQty"])
    (hasheq 'module "g2_15_typed" 'types ttypes 'transitions rows
            'signature (hasheq 'state (list (hasheq 'name "xs" 'len 2 'diag "x" 'type xs-type)
                                            (hasheq 'name "ys" 'len 2 'min 0 'max 1 'diag "y"))
                               'selector (hasheq 'name "op")
                               'input (list (hasheq 'name "src") (hasheq 'name "q" 'type "MaybeQty")
                                            (hasheq 'name "who" 'type "Name"))
                               'output (hasheq 'tag (hasheq 'reject -1))
                               'contracts (hasheq 'keep 0))))
  (define src-ok '(("<=" 0 "src") ("<=" "src" 1)))
  (define t-rows
    (list (list "fill" `("and" ,@src-ok) '("set" "xs" "src" ("some" ("get_or" "q" 0))) "ys" "keep" fx)
          (list "clear" `("and" ,@src-ok) '("set" "xs" "src" ("none")) "ys" "keep" fx)
          (list "copy" `("and" ,@src-ok) '("set" "xs" "src" "q") "ys" "keep" fx)
          (list "named" `("and" ,@src-ok ("=" "who" ("lit" "Name" "admin"))) "xs" "ys" "keep" fx)))
  (define typed (tspec t-rows))
  ;; KM-12: `none` pins the payload to its canonical filler; wf_T is obliged of
  ;; every state write, so a payload left nonzero is a proof failure (rule wf).
  ;; "copy" proves only because wf_T of the input q is assumed.
  (check-false (diag (lambda () (kir-verify (elaborate-spec typed) kir-rules)))
               "KM-12: none pins the payload (wf obliged on every state write)")
  (define erased (elaborate-spec typed))
  (define (junk-clear col)
    (hash-set erased 'transitions
              (for/list ([r (hash-ref erased 'transitions)])
                (if (equal? (car r) "clear") (list-set r 3 col) r))))
  (check-equal? (hash-ref (diag (lambda () (kir-verify (junk-clear '("set" "xs__val" "src" 5)) kir-rules))) 'rule) "wf")
  (check-false (diag (lambda () (kir-verify (junk-clear '("set" "xs__val" "src" 0)) kir-rules))))
  ;; An empty domain is refused, not used vacuously.
  (check-true (string-contains? (hash-ref (diag (lambda () (kir-verify (hash-set erased 'signature (hash-set (hash-ref erased 'signature) 'wf '(#f)))
                                                                       kir-rules))) 'reason)
                                "is empty"))
  ;; k-valid-state checks wf_T: tag 0 with payload 5 is not a valid frame.
  (define es (parse-signature erased))
  (define (valid? tags vals) (k-valid-state D-conc es (k-env es (list tags vals '(0 0)) 0 (make-list 9 0))))
  (check-true (valid? '(0 1) '(0 7)))
  (check-false (valid? '(0 1) '(5 7)))
  ;; End to end: TV1/TV2, the erased spec returned as kir (written as <module>.kir.json).
  (define tc (kir-compile typed "g2_15_typed"))
  (check-equal? (hash-ref (compiled-tv tc) 'step) "unsat")
  (check-equal? (compiled-kir tc) erased)
  (check-equal? (hash-ref erased 'interned) (list (hasheq 'input "lit__n0" 'type "Name" 'text "admin")))
  (check-false (compiled-kir (kir-compile (hash-set (spec/no-conserved (list derived-row)) 'module "g1_spec") "g1_spec")))
  ;; A user-written leaf is refused in an untyped spec too (it would build a __ name).
  (check-equal? (hash-ref (diag (lambda () (kir-compile (hash-set (spec/no-conserved (list derived-row)) 'signature
                                                                  (hash-set (signature #:conserved? #f #:contracts (hasheq 'keep 0))
                                                                            'input (list (hasheq 'name "src") (hasheq 'name "qty" 'leaf '("a")))))
                                                        "g1_spec"))) 'rule)
                "shape")
  ;; KM-18 end to end: a text leaf in persistent state is rejected.
  (check-equal? (hash-ref (diag (lambda () (kir-compile (tspec (list (list "n" #t "xs" "ys" "keep" fx)) #:state "Name")
                                                        "g2_15_typed"))) 'rule)
                "text-state"))

;; ---- G2-17: bounded maps (KM-16) ----
(module+ test
  (require (only-in "../kir-interp.rkt" k-step k-env) (only-in "../kir-dom.rkt" D-conc)
           (only-in "../obligations-report.rkt" obligations-report)
           (only-in "../kir-compile.rkt" compiled-sig compiled-rows compiled-live compiled-manifest compiled-erased))
  (define mtypes (hasheq 'Qty (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 1000)
                         'Book (hasheq 'map (hasheq 'key "Qty" 'val "Qty" 'cap 2 'strategy "bounded"
                                                    'assumption "at most 2 live keys per step"))))
  (define (mspec rows)
    (hasheq 'module "g2_17_map" 'types mtypes 'transitions rows
            'signature (hasheq 'state (list (hasheq 'name "m" 'len 2 'diag "m" 'type "Book"))
                               'selector (hasheq 'name "op")
                               'input (list (hasheq 'name "k" 'type "Qty") (hasheq 'name "v" 'type "Qty"))
                               'output (hasheq 'tag (hasheq 'reject -1))
                               'contracts (hasheq 'keep 0))))
  (define room '("or" ("map_has" "m" "k") ("<" ("map_size" "m") 2)))
  (define m-rows
    (list (list "put" room '("map_insert" "m" "k" "v") "keep" fx)
          (list "del" #t '("map_remove" "m" "k") "keep" fx)
          (list "read" '("=" ("get_or" ("map_lookup" "m" "k") 0) "v") "m" "keep" fx)))
  ;; Guarded by room (the key is present or a slot is free), the insert proves;
  ;; so do remove and lookup.
  (check-false (diag (lambda () (kir-verify (elaborate-spec (mspec m-rows)) kir-rules))))
  ;; KM-16: an insert whose row admits a full map fails the capacity obligation
  ;; (the array-index obligation of the insert's set at slot N).
  (define unguarded (diag (lambda () (kir-verify (elaborate-spec (mspec (list (list "put" #t '("map_insert" "m" "k" "v") "keep" fx))))
                                                  kir-rules))))
  (check-equal? (and unguarded (hash-ref unguarded 'rule)) "array-index"
                "KM-16: an insert into a full map is refused (capacity obligation)")
  ;; At run time (D-conc), the full map takes the reject path: refused, not truncated.
  (define m-em (elaborate-spec (mspec m-rows)))
  (define m-es (parse-signature m-em))
  (define-values (m-clauses m-live m-manifest) (kir-verify m-em kir-rules))
  (define (m-step frame op k v) (k-step D-conc m-es m-clauses (k-env m-es frame op (list k v))))
  (define m-full '((1 1) (4 7) (40 70)))
  (check-equal? (m-step m-full 0 9 90) '((1 1) (4 7) (40 70) -1))
  (check-equal? (m-step m-full 0 7 77) '((1 1) (4 7) (40 77) 0))
  (check-equal? (m-step '((1 0) (4 0) (40 0)) 0 9 90) '((1 1) (4 9) (40 90) 0))
  (check-equal? (m-step m-full 1 4 0) '((0 1) (0 7) (0 70) 1))
  (check-equal? (m-step m-full 2 7 70) '((1 1) (4 7) (40 70) 2))
  ;; obligations.json: the capacity obligations list N and the assumption, labelled bounded.
  (define m-c (kir-compile (mspec m-rows) "g2_17_map"))
  (define m-rep (obligations-report (compiled-sig m-c) (compiled-rows m-c) (compiled-live m-c) (compiled-manifest m-c)
                                  (compiled-erased m-c) (compiled-tv m-c) #:maps (hash-ref m-em 'maps)))
  (define m-put (first (hash-ref m-rep 'transitions)))
  (define m-bounds (for/list ([e (append (hash-ref m-put 'erased) (hash-ref m-put 'eliminated))] #:when (hash-has-key? e 'bound))
                   (hash-ref e 'bound)))
  (check-equal? (remove-duplicates m-bounds)
                (list (hasheq 'map "m" 'N 2 'strategy "bounded" 'assumption "at most 2 live keys per step" 'label "bounded")))
  (check-true (>= (length m-bounds) 3) "every leaf's set carries the capacity obligation")
  (check-equal? (obligations-report (compiled-sig m-c) (compiled-rows m-c) (compiled-live m-c) (compiled-manifest m-c)
                                    (compiled-erased m-c) (compiled-tv m-c))
                (hash-update m-rep 'transitions
                             (lambda (ts) (for/list ([t ts])
                                            (for/fold ([t t]) ([k '(erased eliminated)])
                                              (hash-update t k (lambda (m-es) (for/list ([e m-es]) (hash-remove e 'bound))))))))
                "without maps the report has no bound"))

;; ---- G2-16: outputs O and effect request slots E ----
(module+ test
  (require (only-in "../kir-compile.rkt" compiled-header compiled-step) (only-in "../kir-interp.rkt" k-step)
           (only-in "../residual-eval.rkt" eval-res))
  (define otypes (hasheq 'Qty (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 1000)
                         'MaybeQty (hasheq 'option "Qty")
                         'Job (hasheq 'record '(("n" "Qty" "always") ("m" "MaybeQty" "nullable")))))
  ;; G2-29: complete port records (effect-sig); peek, no request slot, has no result (EM-03).
  (define q-port (hasheq 'name "jobs" 'kind "enqueue" 'sync "async"
                         'ops (list (hasheq 'op "put" 'in "Job" 'out "Qty" 'max_per_step 2)
                                    (hasheq 'op "peek" 'in "Qty" 'out "unit"))
                         'phase '("in_tx") 'failure (hasheq 'policy "swallow") 'dry_run "execute" 'scope_key "tenant" 'delivery "at_least_once" 'model "delayed_fifo" 'verify "forall_valuations"))
  (define (ospec rows #:fields [fields (list (hasheq 'name "n" 'type "Qty") (hasheq 'name "got" 'type "MaybeQty"))]
                 #:rv [rv (hasheq 'n 7)] #:ports [ports (list q-port)] #:types [types otypes])
    (define sg (hasheq 'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 1000 'diag "x"))
                       'selector (hasheq 'name "op")
                       'input (list (hasheq 'name "src") (hasheq 'name "qty"))
                       'output (hasheq 'tag (hasheq 'reject -1) 'fields fields 'reject_values rv)
                       'effects (hasheq 'ports ports)
                       'contracts (hasheq 'keep 0)))
    (define base (hasheq 'module "g2_16_oe" 'transitions rows 'signature sg))
    (if types (hash-set base 'types types) base))
  (define oe-ok '("and" ("<=" 0 "src") ("<=" "src" 1) ("<=" 0 "qty") ("<=" "qty" 1000)))
  ;; G2S-07 slot link: every request slot that can be some has its (emit jobs put _) token
  (define fx-jobs (append fx '(("sql-begin" "s") ("emit" "jobs" "put" "in_tx") ("emit" "jobs" "put" "in_tx") ("sql-commit" "s"))))
  (define o-rows
    (list (list "send" oe-ok '("set" "xs" "src" "qty") "keep" fx-jobs "qty" '("some" "qty")
                '(("some" ("record" "Job" "qty" ("none"))) ("if" (">" "qty" 5) ("some" ("record" "Job" 1 ("some" "qty"))) ("none"))))
          (list "quiet" oe-ok "xs" "keep" fx '("get" "xs" "src") '("none") '())))
  (define oe-typed (ospec o-rows))
  (define oe-erased (elaborate-spec oe-typed))
  (define oe-esg (hash-ref oe-erased 'signature))
  ;; Erasure: n stays one word (kir-sig erases Qty); got is option leaves; two put
  ;; slots of option(Job) (tag, n, m tag, m val); peek declares no max_per_step.
  (check-equal? (map (lambda (oe-h) (cons (hash-ref oe-h 'name) (hash-ref oe-h 'leaf '()))) (hash-ref (hash-ref oe-esg 'output) 'fields))
                '(("n") ("got" "tag") ("got" "val")))
  (check-equal? (for/list ([oe-h (hash-ref (hash-ref oe-esg 'effects) 'slots)]) (list* (hash-ref oe-h 'name) (hash-ref oe-h 'min) (hash-ref oe-h 'max) (hash-ref oe-h 'leaf)))
                '(("jobs" 0 1 "put" "s0" "tag") ("jobs" 0 1000 "put" "s0" "val" "n") ("jobs" 0 1 "put" "s0" "val" "m" "tag")
                  ("jobs" 0 1000 "put" "s0" "val" "m" "val")
                  ("jobs" 0 1 "put" "s1" "tag") ("jobs" 0 1000 "put" "s1" "val" "n") ("jobs" 0 1 "put" "s1" "val" "m" "tag")
                  ("jobs" 0 1000 "put" "s1" "val" "m" "val")))
  (check-equal? (length (hash-ref (hash-ref oe-esg 'output) 'wf)) 3)
  ;; The quiet row's emit array is padded with none (all-minimum words).
  (check-equal? (take-right (second (hash-ref oe-erased 'transitions)) 8) '(0 0 0 0 0 0 0 0))
  (define oe-es (parse-signature oe-erased))
  (check-equal? (map sig-port-name (sig-tail oe-es))
                '("n" "got__tag" "got__val" "jobs__put__s0__tag" "jobs__put__s0__val__n" "jobs__put__s0__val__m__tag"
                  "jobs__put__s0__val__m__val" "jobs__put__s1__tag" "jobs__put__s1__val__n" "jobs__put__s1__val__m__tag"
                  "jobs__put__s1__val__m__val"))
  (check-equal? (sig-tail-rejects oe-es) '(7 0 0 0 0 0 0 0 0 0 0))
  (check-false (diag (lambda () (kir-verify oe-erased kir-rules))))
  ;; G2S-07 slot link: the same rows with the request tokens dropped (G2-16's original fixture) are
  ;; rejected: the slots can be some with no (emit jobs put _) token
  (check-equal? (hash-ref (diag (lambda () (kir-verify (elaborate-spec (ospec (list (list-set (first o-rows) 4 fx) (second o-rows)))) kir-rules))) 'rule)
                "slot-link")
  ;; D-conc: accept emits O and E; reject (guard false, or no clause) gives the reject values and none.
  (match-define (list oe-cl _ _) (call-with-values (lambda () (kir-verify oe-erased kir-rules)) list))
  (define (oe-run op src qty) (k-step D-conc oe-es oe-cl (k-env oe-es (list '(0 0)) op (list src qty))))
  (check-equal? (oe-run 0 1 9) '((0 9) 0 9 1 9 1 9 0 0 1 1 1 9))
  (check-equal? (oe-run 0 1 3) '((0 3) 0 3 1 3 1 3 0 0 0 0 0 0))
  (check-equal? (oe-run 1 0 3) '((0 0) 1 0 0 0 0 0 0 0 0 0 0 0))
  (check-equal? (oe-run 0 2 3) '((0 0) -1 7 0 0 0 0 0 0 0 0 0 0))
  (check-equal? (oe-run 9 0 3) '((0 0) -1 7 0 0 0 0 0 0 0 0 0 0))
  ;; End to end: TV1/TV2 over the O/E words, the residual equals k-step on these
  ;; frames, and the header names every O and E word after the tag.
  (define oe-c (kir-compile oe-typed "g2_16_oe"))
  (check-equal? (hash-ref (compiled-tv oe-c) 'step) "unsat")
  (for ([oe-f '((0 0 0 1 9) (0 0 0 1 3) (0 0 1 0 3) (0 0 0 2 3) (0 0 9 0 3))])
    (define oe-r (apply oe-run (drop oe-f 2)))
    (check-equal? (eval-res (compiled-step oe-c) oe-f) (append (car oe-r) (cdr oe-r))))
  (define oe-h (compiled-header oe-c))
  (check-true (string-contains? oe-h "#define ABI_OUT_WORDS 14\n"))
  (check-true (string-contains? oe-h "#define ABI_TAG_OFF 2\n#define ABI_TAG_REJECT INT64_C(-1)\n"))
  (check-true (string-contains? oe-h "#define ABI_OUT_n_OFF 3\n#define ABI_OUT_got__tag_OFF 4\n#define ABI_OUT_got__val_OFF 5\n#define ABI_EFF_jobs__put__s0__tag_OFF 6\n"))
  (check-true (string-contains? oe-h "#define ABI_EFF_jobs__put__s1__val__m__val_OFF 13\n"))
  (check-true (string-contains? (compiled-erl oe-c) "-module(g2_16_oe)."))
  ;; An untyped spec whose ports declare max_per_step is elaborated too (inline in type).
  (define untyped-port (hasheq 'name "log" 'kind "append" 'sync "async" 'ops (list (hasheq 'op "add" 'in (hasheq 'int (hasheq 'bits 8 'signed #f)) 'out "unit" 'max_per_step 1))
                               'phase '("in_tx") 'failure (hasheq 'policy "swallow") 'dry_run "execute" 'scope_key "tenant" 'delivery "at_least_once" 'model "delayed_fifo" 'verify "forall_valuations"))
  (define oe-u (elaborate-spec (ospec (list (list "send" oe-ok "xs" "keep" (append fx '(("sql-begin" "s") ("emit" "log" "add" "in_tx") ("sql-commit" "s"))) '(("some" "src"))))
                                   #:fields '() #:rv (hasheq) #:ports (list untyped-port) #:types #f)))
  (check-equal? (length (hash-ref (hash-ref (hash-ref oe-u 'signature) 'effects) 'slots)) 2)
  (check-false (diag (lambda () (kir-verify oe-u kir-rules))))
  ;; Must-fail: an output word outside its bounds (rule output-value).
  (define (oe-erow i col) (hash-set oe-erased 'transitions (list (list-set (first (hash-ref oe-erased 'transitions)) i col)
                                                         (second (hash-ref oe-erased 'transitions)))))
  (check-equal? (hash-ref (diag (lambda () (kir-verify (oe-erow 5 '("+" "qty" 1)) kir-rules))) 'rule) "output-value")
  ;; Must-fail: a slot whose tag is none but whose payload is not canonical (output.wf).
  (check-equal? (hash-ref (diag (lambda () (kir-verify (oe-erow 11 5) kir-rules))) 'rule) "wf")
  ;; Must-fail: an option output left with junk under none.
  (check-equal? (hash-ref (diag (lambda () (kir-verify (oe-erow 6 0) kir-rules))) 'rule) "wf")
  ;; Must-fail: reject values that break output.wf (a reject value of 5 for a none payload).
  (define oe-bad-rv (hash-set oe-erased 'signature (hash-update oe-esg 'output (lambda (o) (hash-update o 'reject_values (lambda (oe-r) (hash-set oe-r 'got__val 5)))))))
  (check-equal? (hash-ref (diag (lambda () (kir-verify oe-bad-rv kir-rules))) 'rule) "wf")
  ;; Elaborator refusals: more emits than max_per_step; reject_values on a multi-word
  ;; output; user-written output.wf, effects.slots or output leaf; a wrong row arity.
  (define (oe-erule sp) (hash-ref (diag (lambda () (elaborate-spec sp))) 'rule))
  (check-equal? (oe-erule (ospec (list (list-set (first o-rows) 7 '(("none") ("none") ("none")))))) "row")
  (check-equal? (oe-erule (ospec o-rows #:rv (hasheq 'got 0))) "type")
  (check-equal? (oe-erule (hash-set oe-typed 'signature (hash-update (hash-ref oe-typed 'signature) 'output (lambda (o) (hash-set o 'wf '()))))) "shape")
  (check-equal? (oe-erule (hash-set oe-typed 'signature (hash-update (hash-ref oe-typed 'signature) 'effects (lambda (o) (hash-set o 'slots '()))))) "shape")
  (check-equal? (oe-erule (ospec o-rows #:fields (list (hasheq 'name "n" 'type "Qty" 'leaf '("a"))))) "shape")
  (check-equal? (oe-erule (ospec (list (take (first o-rows) 7)))) "row")
  (check-equal? (oe-erule (ospec o-rows #:ports (list (hash-set q-port 'ops (list (hasheq 'op "put" 'in "Job" 'max_per_step 0)))))) "shape")
  ;; Declared but not elaborated fails closed in kir-sig (the inverse of KM-15).
  (check-equal? (hash-ref (diag (lambda () (kir-verify (hash-set oe-erased 'signature (hash-update oe-esg 'effects (lambda (e) (hash-remove e 'slots)))) kir-rules))) 'rule) "erasure"))

;; ---- G2-16 x G2-17: a bounded map beside outputs O and request slots E ----
(module+ test
  (define (moe-spec rows #:out-type [ot (hasheq 'option "Qty")] #:in-type [it "Qty"])
    (define sg (hash-ref (mspec rows) 'signature))
    (hash-set (mspec rows) 'signature
              (hash-set* sg 'output (hasheq 'tag (hasheq 'reject -1) 'fields (list (hasheq 'name "got" 'type ot)))
                         'effects (hasheq 'ports (list (hasheq 'name "log" 'kind "append" 'sync "async"
                                                               'ops (list (hasheq 'op "add" 'in it 'out "unit" 'max_per_step 1))
                                                               'phase '("in_tx") 'failure (hasheq 'policy "swallow") 'dry_run "execute" 'scope_key "tenant" 'delivery "at_least_once" 'model "delayed_fifo" 'verify "forall_valuations"))))))
  (define moe-rows
    (list (list "put" room '("map_insert" "m" "k" "v") "keep" (append fx '(("sql-begin" "s") ("emit" "log" "add" "in_tx") ("sql-commit" "s"))) '("map_lookup" "m" "k") '(("some" "v")))
          (list "read" #t "m" "keep" fx '("map_lookup" "m" "k") '())))
  (define moe-em (elaborate-spec (moe-spec moe-rows)))
  ;; Both elaborator outputs: the maps record and the O/E leaves.
  (check-equal? (map (lambda (h) (hash-ref h 'field)) (hash-ref moe-em 'maps)) '("m"))
  (check-equal? (map (lambda (h) (cons (hash-ref h 'name) (hash-ref h 'leaf))) (hash-ref (hash-ref (hash-ref moe-em 'signature) 'output) 'fields))
                '(("got" "tag") ("got" "val")))
  (check-equal? (length (hash-ref (hash-ref (hash-ref moe-em 'signature) 'effects) 'slots)) 2)
  (check-false (diag (lambda () (kir-verify moe-em kir-rules))))
  ;; D-conc: the lookup output sees the pre-state; a full map rejects with O/E canonical.
  (define moe-es (parse-signature moe-em))
  (define-values (moe-cl _moe-live _moe-man) (kir-verify moe-em kir-rules))
  (define (moe-step frame op k v) (k-step D-conc moe-es moe-cl (k-env moe-es frame op (list k v))))
  (check-equal? (moe-step '((1 1) (4 7) (40 70)) 0 7 77) '((1 1) (4 7) (40 77) 0 1 70 1 77))
  (check-equal? (moe-step '((1 1) (4 7) (40 70)) 0 9 90) '((1 1) (4 7) (40 70) -1 0 0 0 0))
  (check-equal? (moe-step '((1 0) (4 0) (40 0)) 1 4 0) '((1 0) (4 0) (40 0) 1 1 40 0 0))
  ;; A map is a state field's type only: not an output, not a request slot's payload.
  (check-equal? (hash-ref (diag (lambda () (elaborate-spec (moe-spec moe-rows #:out-type "Book")))) 'rule) "map")
  (check-equal? (hash-ref (diag (lambda () (elaborate-spec (moe-spec moe-rows #:in-type "Book")))) 'rule) "map"))
