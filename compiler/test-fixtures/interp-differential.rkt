#lang rosette
;; TEST-ONLY (G1-05). Differential tests of the K-IR interpreter against the old
;; semantics, run before eval-core is deleted (G1-DESIGN R2, Critic D6):
;;
;;  (1) k-eval under D-conc = eval-core on every elaborated clause expression over
;;      the 10k oracle corpus inputs, and on >= 1000 random well-sorted
;;      elaborated ASTs;
;;  (2) k-step under D-conc = a FROZEN COPY of the old oracle dispatch
;;      (checks/oracle.rkt:9-16 at 4fa3461) on the 10k corpus, for v1 and v2;
;;  (3) D-sym with checking raises the same (rule, expr) as eval-core on
;;      core.rkt's failing cases (core.rkt:93-94) and a few more;
;;  (5) symbolic: k-eval under D-sym (no check) = eval-core per elaborated clause,
;;      proved with `verify` under the signature domain;
;;  (6) a frozen-heavy supplementary corpus with pinned seeds (the oracle corpus
;;      freezes an account only at i >= 9980), with a coverage floor.
;;
;; The seed-42 corpus generator (checks/oracle.rkt:19-37) is vendored here too,
;; because oracle.rkt is a top-level script that reads argv. The vendored corpus
;; and the vendored dispatch are bound to the real ones: their oracle-input,
;; oracle-expected and oracle.terms bytes must hash to the G1-03 golden pins
;; (checks/golden/ledger-v{1,2}.sha256).
;;
;; G1-12 retires this file together with eval-core. It lives under test-fixtures/
;; because it names the ledger's fields; the kir-* modules stay app-neutral.
;; Never require it outside a `test` submodule.

(module+ test
  (require rackunit json racket/runtime-path racket/list racket/string racket/file
           (only-in racket/base sha256-bytes) (only-in file/sha1 bytes->hex-string)
           (only-in "../compiler.rkt" checked-ledger)
           (only-in "../core.rkt" eval-core bounded-array bounded-array-cells bounded-array?)
           (only-in "../sequent.rkt" term term-value term-sort hi lo)
           "../kir-sig.rkt" "../kir-interp.rkt" "../kir-dom.rkt" "../diagnostics.rkt" "../vc-scope.rkt"
           (only-in "../../specs/ledger-policy.rkt" rules))
  (current-bitwidth #f)

  (define-runtime-path v1-path "../../specs/ledger.json")
  (define-runtime-path v2-path "../../specs/ledger-v2.json")
  (define-runtime-path v1-golden "../../checks/golden/ledger-v1.sha256")
  (define-runtime-path v2-golden "../../checks/golden/ledger-v2.sha256")

  ;; ---- Frozen copy of the old oracle dispatch (checks/oracle.rkt:9-16) --------
  (define ((old-step clauses) b f e from to a)
    (define env (hash "balances" (bounded-array b hi) "frozen" (bounded-array f 1)
                      "from" from "to" to "amount" a))
    (define (value expr) (term-value (eval-core expr env)))
    (match (findf (lambda (row) (= e (first row))) clauses)
      [(list tag guard nb nf) #:when (value guard)
       (list (bounded-array-cells (value nb)) (bounded-array-cells (value nf)) tag)]
      [_ (list b f -1)]))

  ;; ---- Vendored seed-42 corpus generator (checks/oracle.rkt:19-37) ------------
  ;; Returns the rows (bs fs e from to a nb nf tag) and the three files' bytes.
  (define (frame xs) (string-join (map number->string xs)))
  (define (tuple xs) (format "{~a}" (string-join (map number->string xs) ",")))
  (define (oracle-corpus n step)
    (define-values (inputs results terms)
      (values (open-output-bytes) (open-output-bytes) (open-output-bytes)))
    (define rows
      (parameterize ([current-pseudo-random-generator (make-pseudo-random-generator)])
        (random-seed 42)
        (let loop ([i 0] [b (make-list n 0)] [f (make-list n 0)] [acc '()])
          (if (= i 10000)
              (reverse acc)
              (let* ([bs b] [fs f]
                     [e (cond [(zero? i) 0] [(= i 1) 1] [(>= i 9980) (random 5)] [else (random 3)])]
                     [from (if (= i 1) 0 (- (random (+ n 2)) 1))]
                     [to (if (zero? i) 0 (- (random (+ n 2)) 1))]
                     [a (cond [(zero? i) hi] [(= i 1) (- hi 50)] [else (- (random 200) 50)])])
                (match-define (list nb nf tag) (step bs fs e from to a))
                (fprintf inputs "~a~n" (frame (append bs fs (list e from to a))))
                (fprintf results "~a~n" (frame (append nb nf (list tag))))
                (fprintf terms "{~a,~a,~a,~a,~a,~a,{~a,~a,~a}}.~n"
                         (tuple bs) (tuple fs) e from to a (tuple nb) (tuple nf) tag)
                (loop (add1 i) nb nf (cons (list bs fs e from to a nb nf tag) acc)))))))
    (values rows (hash "oracle-input" (get-output-bytes inputs)
                       "oracle-expected" (get-output-bytes results)
                       "oracle.terms" (get-output-bytes terms))))

  (define (golden-hashes path)
    (for/hash ([line (file->lines path)]
               #:unless (or (string=? line "") (string-prefix? line "#")))
      (match (regexp-match #px"^([0-9a-f]{64})  (\\S+)$" line)
        [(list _ h name) (values name h)]
        [_ (error 'golden "unparsable line ~s" line)])))
  (define (sha256-hex bs) (bytes->hex-string (sha256-bytes (open-input-bytes bs))))

  ;; ---- Helpers shared by the differentials -------------------------------------
  (define (old-env s b f e from to a)
    (hash "balances" (bounded-array b hi) "frozen" (bounded-array f 1)
          "event" e "from" from "to" to "amount" a))
  (define (new-env s b f e from to a) (k-env s (list b f) e (list from to a)))
  ;; Old and new results agree: same sort and same value (arrays by cells).
  (define (same-result? old new)
    (and (eq? (term-sort old) (term-sort new))
         (if (eq? (term-sort old) 'array)
             (equal? (bounded-array-cells (term-value old)) (kvec-cells (term-value new)))
             (equal? (term-value old) (term-value new)))))
  (define (clause-exprs clause) (cdr clause)) ; guard, then each update column

  (define (load p) (call-with-input-file p read-json))

  (define frozen-decisive-floor 100)

  (for ([spec-path (list v1-path v2-path)] [golden-path (list v1-golden v2-golden)])
    (define spec (load spec-path))
    (define s (parse-signature spec))
    (define n (hash-ref spec 'accounts))
    (define clauses (checked-ledger spec rules))
    (define label (path->string spec-path))
    (define step (old-step clauses))
    (check-equal? (map first clauses) (range (length (hash-ref spec 'transitions)))
                  (format "~a: every row is live" label))

    ;; The vendored corpus and dispatch reproduce the golden oracle files.
    (define-values (rows files) (oracle-corpus n step))
    (define golden (golden-hashes golden-path))
    (check-equal? (sort (hash-keys golden) string<?) '("oracle-expected" "oracle-input" "oracle.terms"))
    (for ([(name h) (in-hash golden)])
      (check-equal? (sha256-hex (hash-ref files name)) h
                    (format "~a: vendored ~a matches the G1-03 golden" label name)))
    (check-equal? (length rows) 10000)

    ;; (2) k-step under D-conc = the old dispatch, row by row.
    (define first-step-divergence
      (for/first ([r rows] [i (in-naturals)]
                  #:unless (match r
                             [(list bs fs e from to a nb nf tag)
                              (equal? (k-step D-conc s clauses (new-env s bs fs e from to a))
                                      (list nb nf tag))]))
        (list i r)))
    (check-false first-step-divergence (format "~a: k-step = old dispatch on the 10k corpus" label))

    ;; (1a) k-eval under D-conc = eval-core on every clause expression x corpus input.
    (define (eval-divergence inputs)
      (for*/first ([r inputs]
                   [c clauses]
                   [x (clause-exprs c)]
                   #:unless (match r
                              [(list bs fs e from to a _ ...)
                               (same-result? (eval-core x (old-env s bs fs e from to a))
                                             (k-eval D-conc s x (new-env s bs fs e from to a) #t))]))
        (list x r)))
    (check-false (eval-divergence rows) (format "~a: k-eval = eval-core on clauses x 10k corpus" label))

    ;; (5) Symbolic: per clause, k-eval D-sym/no-check = eval-core under the domain.
    (define cells
      (for/list ([f (sig-fields s)])
        (for/list ([i (in-range (sig-field-len f))])
          (constant (string->symbol (format "~a~a" (sig-field-diag f) i)) integer?))))
    (define-symbolic* event from to amount integer?)
    (define domain
      (apply && (append (for*/list ([(f cs) (in-parallel (sig-fields s) cells)] [c cs])
                          (<= (sig-field-min f) c (sig-field-max f)))
                        (for/list ([p (sig-inputs s)] [v (list from to amount)])
                          (<= (sig-port-min p) v (sig-port-max p))))))
    (define sym-old (old-env s (first cells) (second cells) event from to amount))
    (define sym-new (new-env s (first cells) (second cells) event from to amount))
    (for* ([c clauses] [x (clause-exprs c)])
      (define old (fresh-vc (eval-core x sym-old)))
      (define new (fresh-vc (k-eval D-sym/no-check s x sym-new #t)))
      (check-equal? (term-sort new) (term-sort old))
      (define same
        (if (eq? (term-sort old) 'array)
            (apply && (map equal? (bounded-array-cells (term-value old)) (kvec-cells (term-value new))))
            (equal? (term-value old) (term-value new))))
      (check-true (unsat? (fresh-vc (verify (assert (=> domain same)))))
                  (format "~a: symbolic k-eval = eval-core on ~s" label x)))

    ;; (6) Frozen-heavy corpus, pinned seeds. Each step draws a fresh state with
    ;; about half the accounts frozen (freeze is irreversible, so trajectories
    ;; would stay all-frozen or all-thawed) and an event from all rows plus one
    ;; unknown id. A step is frozen-decisive when thawing `from` alone changes the
    ;; old dispatch's tag from reject to accept.
    (for ([seed '(7 2026)])
      (define steps
        (parameterize ([current-pseudo-random-generator (make-pseudo-random-generator)])
          (random-seed seed)
          (for/list ([_ (in-range 4000)])
            (define bs (for/list ([_ (in-range n)])
                         (case (random 4) [(0) 0] [(1) (random 300)] [(2) (- hi (random 300))] [else (random 100000)])))
            (define fs (for/list ([_ (in-range n)]) (random 2)))
            (define e (random (add1 (length clauses))))
            (define from (- (random (+ n 2)) 1))
            (define to (- (random (+ n 2)) 1))
            (define a (case (random 5) [(0) hi] [(1) (- (random 20) 10)] [else (random 400)]))
            (list bs fs e from to a))))
      (define decisive
        (for/sum ([st steps])
          (match-define (list bs fs e from to a) st)
          (define tag (third (step bs fs e from to a)))
          (define thawed (if (< -1 from n) (list-set fs from 0) fs))
          (if (and (= tag -1) (= 1 (if (< -1 from n) (list-ref fs from) 0))
                   (not (= -1 (third (step bs thawed e from to a)))))
              1 0)))
      (check-true (>= decisive frozen-decisive-floor)
                  (format "~a seed ~a: ~a frozen-decisive steps (floor ~a)" label seed decisive frozen-decisive-floor))
      (define full (for/list ([st steps]) (append st (apply step st))))
      (check-false (for/first ([r full] #:unless (match r
                                                    [(list bs fs e from to a nb nf tag)
                                                     (equal? (k-step D-conc s clauses (new-env s bs fs e from to a))
                                                             (list nb nf tag))]))
                     r)
                   (format "~a seed ~a: k-step = old dispatch on the frozen-heavy corpus" label seed))
      (check-false (eval-divergence full)
                   (format "~a seed ~a: k-eval = eval-core on the frozen-heavy corpus" label seed))))

  ;; ---- (1b) Random well-sorted elaborated ASTs ----------------------------------
  (define v1-sig (parse-signature (load v1-path)))
  (define (random-asts count seed)
    (parameterize ([current-pseudo-random-generator (make-pseudo-random-generator)])
      (random-seed seed)
      (define (lit) (case (random 6) [(0) hi] [(1) (- hi (random 5))] [(2) (random 1000000)] [else (random 6)]))
      (define (int-var) (list-ref '("event" "from" "to" "amount") (random 4)))
      (define (gen-arr d)
        (if (or (zero? d) (< (random 3) 1))
            (list-ref '("balances" "frozen") (random 2))
            (list "set" (gen-arr (sub1 d)) (gen-int (sub1 d)) (gen-int (sub1 d)))))
      (define (gen-int d)
        (case (if (zero? d) (random 2) (random 7))
          [(0) (lit)]
          [(1) (int-var)]
          [(2 3) (list "get" (gen-arr (sub1 d)) (gen-int (sub1 d)))]
          [(4) (list "+" (gen-int (sub1 d)) (gen-int (sub1 d)))]
          [(5) (list "-" (gen-int (sub1 d)) (gen-int (sub1 d)))]
          [else (list "sum" (gen-arr (sub1 d)))]))
      (define (gen-bool d)
        (case (if (zero? d) 0 (random 4))
          [(0) (if (zero? d) #t (list (list-ref '("=" "!=" ">" "<=") (random 4)) (gen-int 1) (gen-int 1)))]
          [(1) (list "and" (gen-bool (sub1 d)) (gen-bool (sub1 d)))]
          [else (list (list-ref '("=" "!=" ">" "<=") (random 4)) (gen-int (sub1 d)) (gen-int (sub1 d)))]))
      (define (gen-env)
        (define (cell) (case (random 3) [(0) (random 3)] [(1) (- hi (random 3))] [else (random 1000)]))
        (define (input) (case (random 3) [(0) (- (random 7) 1)] [(1) (- hi (random 3))] [else (- (random 2000) 1000)]))
        (list (for/list ([_ 4]) (cell)) (for/list ([_ 4]) (random 2)) (input) (input) (input) (input)))
      (for/list ([i (in-range count)])
        (define d (add1 (random 4)))
        (list (case (modulo i 3) [(0) (gen-int d)] [(1) (gen-bool d)] [else (gen-arr d)])
              (for/list ([_ 10]) (gen-env))))))
  (define asts (random-asts 1500 4242))
  (check-true (>= (length (remove-duplicates (map first asts))) 1000) "at least 1000 distinct random ASTs")
  (check-false
   (for*/first ([item asts]
                [en (second item)]
                #:unless (match en
                           [(list bs fs e from to a)
                            (same-result? (eval-core (first item) (old-env v1-sig bs fs e from to a))
                                          (k-eval D-conc v1-sig (first item) (new-env v1-sig bs fs e from to a) #t))]))
     (list (first item) en))
   "k-eval = eval-core on random well-sorted ASTs")

  ;; ---- (3) Same diagnostics on core.rkt's failing cases --------------------------
  ;; core.rkt:85-94 uses balances (1 2 3 4), frozen (0 0 1 0) and a symbolic index.
  (define idx-sig
    (parse-signature
     (hasheq 'accounts 4 'transitions '()
             'signature
             (hasheq 'state (list (hasheq 'name "balances" 'len 4 'min 0 'max hi 'diag "balance" 'wire "b")
                                  (hasheq 'name "frozen" 'len 4 'min 0 'max 1 'diag "frozen" 'wire "f"))
                     'selector (hasheq 'name "event" 'wire "e")
                     'input (list (hasheq 'name "index" 'wire "i"))
                     'output (hasheq 'tag (hasheq 'wire "tag" 'reject -1))
                     'contracts (hasheq 'preserve 0)))))
  (define-symbolic index b0 b1 b2 b3 integer?)
  (define (diag-of thunk)
    (with-handlers ([exn:diagnostic? (lambda (e) (define p (exn:diagnostic-payload e))
                                       (list (hash-ref p 'rule) (hash-ref p 'expr)))])
      (thunk) 'ok))
  ;; Both run outside any with-vc, so a diagnostic propagates as exn:diagnostic.
  (define (compare-diag expr bal path)
    (define old (diag-of (lambda () (eval-core expr (hash "balances" (bounded-array bal hi)
                                                           "frozen" (bounded-array '(0 0 1 0) 1)
                                                           "index" index)
                                               path #:check? #t))))
    (define new (diag-of (lambda () (k-eval D-sym/check idx-sig expr
                                            (k-env idx-sig (list bal '(0 0 1 0)) 0 (list index))
                                            path))))
    (check-equal? new old (format "same diagnostic on ~s" expr))
    old)
  ;; The two failing cases of core.rkt:93-94.
  (check-equal? (compare-diag '("get" "balances" "index") '(1 2 3 4) #t)
                (list "array-index" (~s '("get" "balances" "index"))))
  (check-equal? (compare-diag '("set" "frozen" 0 2) '(1 2 3 4) #t)
                (list "array-value" (~s '("set" "frozen" 0 2))))
  ;; And their passing neighbours (core.rkt:90-92).
  (check-equal? (compare-diag '("get" "balances" "index") '(1 2 3 4) (<= 0 index 3)) 'ok)
  (check-equal? (compare-diag '("sum" ("set" "balances" 0 5)) '(1 2 3 4) #t) 'ok)
  ;; Signed range on +, - and sum; an index failure inside the right side of `and`.
  (define sym-bal (list b0 b1 b2 b3))
  (define bal-domain (apply && (map (lambda (b) (<= 0 b hi)) sym-bal)))
  (check-equal? (compare-diag '("+" "index" 1) '(1 2 3 4) #t)
                (list "signed-range" (~s '("+" "index" 1))))
  (check-equal? (compare-diag '("-" 0 "index") '(1 2 3 4) (<= lo index hi))
                (list "signed-range" (~s '("-" 0 "index"))))
  (check-equal? (compare-diag '("sum" "balances") sym-bal bal-domain)
                (list "signed-range" (~s '("sum" "balances"))))
  (check-equal? (compare-diag '("and" ("<=" "index" 3) ("=" ("get" "balances" "index") 0)) '(1 2 3 4) #t)
                (list "array-index" (~s '("get" "balances" "index"))))
  (check-equal? (compare-diag '("and" ("<=" 0 "index") ("and" ("<=" "index" 3) ("=" ("get" "balances" "index") 0)))
                              '(1 2 3 4) #t)
                'ok)
  (check-equal? (compare-diag '("set" "balances" "index" ("+" ("get" "balances" "index") 1)) sym-bal
                              (&& bal-domain (<= 0 index 3)))
                (list "signed-range" (~s '("+" ("get" "balances" "index") 1)))))
