#lang rosette
;; Translation validation (G1-DESIGN §7). Trusted. It takes the partial evaluator
;; (kir-pe.rkt, untrusted) out of the TCB: every compile re-proves the residual
;; against the interpreter with Z3, and only accepts or rejects. Nothing here
;; changes the emitted bytes.
;;
;;  TV1 (tv-step, tv-valid)  equivalence. Over fresh symbolic frame words w:
;;        step:  domain(w) => eval-res(step, w) = k-step under D-sym/no-check over
;;               ALL clauses (unpruned, so pruning is validated, not trusted);
;;        valid: int64(w)  => eval-res(valid, w) = k-valid-state (the validator
;;               must be right on every int64 frame, not only on valid ones).
;;  TV2 (tv-range)  per-node int64 range. Walks the FINAL residual tracking the
;;        path condition pc of the enclosing `if`s; every add/sub node v must
;;        satisfy domain(w) /\ pc => lo <= v <= hi. This is what makes plain
;;        int64_t +/- in the C lowering free of undefined behaviour.
;;  Manifest (check-erased)  every obligation the partial evaluator erased, named
;;        by its row, is one kir-verify discharged (erased is a subset of
;;        discharged, per live transition).
;;
;; domain(w): state cells within their signature field's min/max, the selector
;; and inputs within their port bounds (int64 unless declared).
;;
;; Failures are diagnostics with stage "specialize": rule "translation-validation"
;; (TV1, with the counterexample under the signature's model keys),
;; "residual-range" (TV2) or "erased-obligation" (manifest). A solver result other
;; than unsat (including a timeout) is a failure.
;;
;; App-neutral: every name comes from the signature or the spec rows. The
;; residual programs and the erased log are data; this module does not depend on
;; the partial evaluator.
(require racket/match racket/list
         (only-in "sequent.rkt" discharge diagnostic-vars lo hi)
         "diagnostics.rkt" "vc-scope.rkt" "kir-sig.rkt" "kir-interp.rkt" "kir-dom.rkt"
         "prims.rkt" "residual.rkt")
(provide tv-step tv-valid tv-range check-erased obligations-report translation-validate)

;; ---- Symbolic frame -----------------------------------------------------------
;; words: one fresh integer per input word (sig-in-words order). env: the k-step
;; environment over them. domain / int64: assumptions. model: key -> word, for
;; counterexamples (the signature's model keys, plus the selector name when it
;; does not collide with one).
(struct frame (words env domain int64 model))

(define (symbolic-frame s)
  (define fields (sig-fields s))
  (define cells
    (for/list ([f fields])
      (for/list ([_ (in-range (sig-field-len f))]) (define-symbolic* w integer?) w)))
  (define-symbolic* sel integer?)
  (define inputs (for/list ([_ (sig-inputs s)]) (define-symbolic* w integer?) w))
  (define words (append (append* cells) (list sel) inputs))
  (define ports (cons (sig-selector s) (sig-inputs s)))
  (define domain
    (apply && (append (for*/list ([(f cs) (in-parallel fields cells)] [c cs])
                        (<= (sig-field-min f) c (sig-field-max f)))
                      (for/list ([p ports] [x (cons sel inputs)])
                        (<= (sig-port-min p) x (sig-port-max p))))))
  (define int64 (apply && (for/list ([w words]) (<= lo w hi))))
  (define keyed
    (for/hash ([key (sig-model-keys s)] [v (append inputs (append* cells))]) (values key v)))
  (define selector-name (sig-port-name (sig-selector s)))
  (define model (if (hash-has-key? keyed selector-name) keyed (hash-set keyed selector-name sel)))
  (frame words (k-env s cells sel inputs) domain int64 model))

;; Evaluates thunk with an empty vc and fails closed unless no path raised: under
;; a symbolic `if`, Rosette turns an error in one branch into an assertion, which
;; would silently restrict the comparison to the other paths.
(define (pure what thunk)
  (define r (with-vc vc-true (thunk)))
  (when (failed? r) (raise (result-value r)))
  (unless (vc-true? (result-state r))
    (error 'kir-tv "internal: ~a fails on some symbolic path" what))
  (result-value r))

(define (flat-step out) (append (append* (drop-right out 1)) (list (last out))))

(define-syntax-rule (in-stage rule body ...)
  (with-diagnostics "specialize" rule 'null body ...))

;; ---- TV1 ----------------------------------------------------------------------
;; clauses: (id guard column ...) for EVERY row (unpruned). step: residual prog.
(define (tv-step s clauses step)
  (in-stage "translation-validation"
    (define fr (symbolic-frame s))
    (define got (pure "eval-res step" (lambda () (eval-res step (frame-words fr)))))
    (define reference (flat-step (pure "k-step" (lambda () (k-step D-sym/no-check s clauses (frame-env fr))))))
    (parameterize ([diagnostic-vars (frame-model fr)])
      (discharge (frame-domain fr) (equal? got reference) '(translation-validation step)
                 "translation-validation"))))

(define (tv-valid s valid)
  (in-stage "translation-validation"
    (define fr (symbolic-frame s))
    (define got (pure "eval-res valid" (lambda () (eval-res valid (frame-words fr)))))
    (define reference (list (pure "k-valid-state" (lambda () (k-valid-state D-sym/no-check s (frame-env fr))))))
    (parameterize ([diagnostic-vars (frame-model fr)])
      (discharge (frame-int64 fr) (equal? got reference) '(translation-validation valid)
                 "translation-validation"))))

;; ---- TV2 ----------------------------------------------------------------------
(define range-ops '(add sub))

(define (atom->datum a) (match a [(i64 n) (list 'i64 n)] [(bool b) (list 'bool b)] [x x]))

;; -> the number of range nodes proved.
(define (tv-range s p)
  (in-stage "residual-range"
    (residual-wf p)
    (define fr (symbolic-frame s))
    (define nodes '()) ; reversed (pc value source)
    (define (value a env) (match a [(i64 n) n] [(bool b) b] [(? symbol? x) (hash-ref env x)]))
    (define (walk b env pc)
      (define inner
        (for/fold ([env env]) ([bd (block-binds b)])
          (define vals
            (match (bind-rhs bd)
              [(prim-rhs op args)
               (define v (apply prim-apply op (for/list ([a args]) (value a env))))
               (when (memq op range-ops)
                 (set! nodes (cons (list pc v (list* (param-name (first (bind-vars bd))) op (map atom->datum args)))
                                   nodes)))
               (list v)]
              [(if-rhs c then else)
               (define cv (value c env))
               (define tv (walk then env (&& pc cv)))
               (define ev (walk else env (&& pc (! cv))))
               (for/list ([x tv] [y ev]) (if cv x y))]))
          (for/fold ([env env]) ([v (bind-vars bd)] [x vals]) (hash-set env (param-name v) x))))
      (for/list ([a (block-results b)]) (value a inner)))
    (pure "residual walk"
          (lambda () (walk (prog-body p) (for/hasheq ([pm (prog-params p)] [w (frame-words fr)])
                                           (values (param-name pm) w))
                           #t)))
    (define ordered (reverse nodes))
    (define (in-range? v) (<= lo v hi))
    ;; One combined query; per-node queries only to name a failing node.
    (define all-safe
      (fresh-vc (verify (assert (=> (frame-domain fr)
                                    (apply && (for/list ([n ordered]) (=> (first n) (in-range? (second n))))))))))
    (unless (unsat? all-safe)
      (parameterize ([diagnostic-vars (frame-model fr)])
        (for ([n ordered])
          (discharge (&& (frame-domain fr) (first n)) (in-range? (second n)) (third n) "residual-range"))))
    (length ordered)))

;; ---- Erased-obligation manifest -----------------------------------------------
;; rows: the spec's transition rows (ids are row indices). manifest: kir-verify's
;; discharged (transition-name rule source-string). erased: the partial
;; evaluator's (clause-id rule source-string).
(define (row-names s rows) (for/list ([row rows]) (sig-row-name s row)))

(define (erased-fail name rule src fmt . args)
  (parameterize ([current-stage "specialize"] [current-rule "erased-obligation"]
                 [current-transition (or name 'null)] [current-expr src])
    (raise-diagnostic (apply format fmt args))))

(define (check-erased s rows live manifest erased)
  (define names (row-names s rows))
  ;; The manifest names transitions, so a row name must identify one row.
  (unless (= (length names) (length (remove-duplicates names)))
    (erased-fail #f #f 'null "transition names are not unique; erased obligations cannot be attributed"))
  (define proved (for/hash ([m manifest]) (values m #t)))
  (for ([e erased])
    (match-define (list id rule src) e)
    (define name (and (exact-integer? id) (memv id live) (list-ref names id)))
    (unless name
      (erased-fail #f rule src "erased obligation ~a ~a is outside every live transition (clause ~s)" rule src id))
    (unless (hash-ref proved (list name rule src) #f)
      (erased-fail name rule src "erased obligation ~a ~a was never discharged" rule src))))

;; The obligations.json content (no timing; deterministic for a given live set).
(define (obligations-report s rows live manifest erased tv)
  (define names (row-names s rows))
  (define erased-named
    (remove-duplicates (for/list ([e erased]) (list (list-ref names (first e)) (second e) (third e)))))
  (define conserved (sig-conserved s))
  (define (entry m)
    (define h (hasheq 'rule (second m) 'expr (third m)))
    (if (and conserved (equal? (second m) "inductive-supply"))
        (hash-set h 'assumes (format "sum(~a) <= ~a before the step" (sig-field-name conserved) hi))
        h))
  (hasheq 'transitions
          (for/list ([name names] [id (in-naturals)])
            (define mine (remove-duplicates (filter (lambda (m) (equal? (first m) name)) manifest)))
            (hasheq 'id id 'name name 'live (and (memv id live) #t)
                    'discharged (length mine)
                    'erased (for/list ([m erased-named] #:when (equal? (first m) name)) (entry m))
                    'eliminated (for/list ([m mine] #:unless (member m erased-named)) (entry m))))
          'pruned (for/list ([name names] [id (in-naturals)] #:unless (memv id live))
                    (hasheq 'id id 'name name))
          'translation_validation tv))

;; Runs TV1 (step, then valid), TV2 (step, then valid) and the manifest check, in
;; that order (TV1 first, so a miscompile is reported as such even when it also
;; breaks a range). -> the obligations report.
(define (translation-validate s rows clauses live manifest step valid erased)
  (tv-step s clauses step)
  (tv-valid s valid)
  (define nodes (+ (tv-range s step) (tv-range s valid)))
  (check-erased s rows live manifest erased)
  (obligations-report s rows live manifest erased
                      (hasheq 'step "unsat" 'valid "unsat" 'residual_range_nodes nodes)))

;; ---- Tests (neutral names; the shipped specs are in test-fixtures/tv-test.rkt) --
(module+ test
  (require rackunit "kir-pe.rkt" (submod "kir-pe.rkt" test-hooks))
  (current-bitwidth #f)
  (define s
    (parse-signature
     (hasheq 'accounts 2
             'signature
             (hasheq 'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 100 'diag "x" 'wire "w"
                                          'conserved (hasheq 'delta "qty"))
                                  (hasheq 'name "ys" 'len 2 'min 0 'max 1 'diag "y" 'wire "v"))
                     'selector (hasheq 'name "op" 'wire "o")
                     'input (list (hasheq 'name "src" 'wire "s") (hasheq 'name "qty" 'wire "q"))
                     'output (hasheq 'tag (hasheq 'wire "r" 'reject -1))
                     'contracts (hasheq 'keep 0 'grow 1))
             'transitions '())))
  (define get-src '("get" "xs" "src"))
  (define src-ok '("and" ("<=" 0 "src") ("<=" "src" 1)))
  ;; Elaborated clauses (binary `and`) whose arithmetic is safe under the guards.
  (define clauses
    (list (list 0 (list "and" '("<=" 0 "src") (list "and" '("<=" "src" 1) (list "<=" "qty" (list "-" 100 get-src))))
                (list "set" "xs" "src" (list "+" get-src "qty")) "ys")
          (list 1 (list "and" '("<=" 0 "src") (list "and" '("<=" "src" 1)
                                                    (list "and" '(">" "qty" 0)
                                                          (list "and" (list "<=" "qty" get-src) '("=" ("get" "ys" "src") 0)))))
                (list "set" "xs" "src" (list "-" get-src "qty")) "ys")
          (list 2 src-ok "xs" '("set" "ys" "src" 1))
          (list 3 '("and" (">" "qty" 0) ("<=" ("+" 1 2) ("get" "xs" 0))) "xs" "ys")
          (list 4 '("and" (">" "qty" 0) (">" 0 "qty")) "xs" "ys"))) ; unsatisfiable guard
  (define rows (for/list ([c clauses] [name '("r0" "r1" "r2" "r3" "r4")])
                 (list name (second c) (third c) (fourth c) "keep" '())))
  (define live '(0 1 2 3))
  (define (diag thunk)
    (with-handlers ([exn:diagnostic? (lambda (e) (define p (exn:diagnostic-payload e))
                                       (list (hash-ref p 'stage) (hash-ref p 'rule)))])
      (thunk) 'ok))
  (define r (specialize s clauses live))
  (define step (pe-result-step r))
  (define valid (pe-result-valid r))
  ;; A manifest that contains every erased obligation by row name.
  (define (manifest-of erased)
    (for/list ([e erased]) (list (sig-row-name s (list-ref rows (first e))) (second e) (third e))))
  (define manifest (append (manifest-of (pe-result-erased r))
                           (list (list "r0" "conservation" "c") (list "r4" "array-index" "p"))))

  ;; Accept: TV1 (the pruned clause 4 has an unsatisfiable guard), TV2, manifest.
  (check-equal? (diag (lambda () (tv-step s clauses step))) 'ok)
  (check-equal? (diag (lambda () (tv-valid s valid))) 'ok)
  (define nodes (tv-range s step))
  (check-true (>= nodes 2) "TV2 sees the add and the sub")
  (check-equal? (tv-range s valid) 0)
  (define report (translation-validate s rows clauses live manifest step valid (pe-result-erased r)))
  (check-equal? (hash-ref report 'pruned) (list (hasheq 'id 4 'name "r4")))
  (check-equal? (hash-ref (hash-ref report 'translation_validation) 'residual_range_nodes) nodes)
  (define t0 (first (hash-ref report 'transitions)))
  (check-equal? (hash-ref t0 'live) #t)
  (check-equal? (hash-ref t0 'eliminated) (list (hasheq 'rule "conservation" 'expr "c")))
  (check-not-false (member (hasheq 'rule "array-index" 'expr (~s get-src)) (hash-ref t0 'erased)))
  (check-equal? (hash-ref (list-ref (hash-ref report 'transitions) 4) 'eliminated)
                (list (hasheq 'rule "array-index" 'expr "p")))
  (check-equal? (hash-ref (list-ref (hash-ref report 'transitions) 4) 'live) #f)

  ;; TV1 compares against the UNPRUNED k-step: dropping the reachable clause 3
  ;; from the live set is rejected.
  (check-equal? (diag (lambda () (tv-step s clauses (pe-result-step (specialize s clauses '(0 1 2))))))
                '("specialize" "translation-validation"))
  ;; ... and the counterexample is reported under the model keys.
  (check-equal? (with-handlers ([exn:diagnostic? (lambda (e) (sort (map symbol->string (hash-keys (hash-ref (exn:diagnostic-payload e) 'model))) string<?))])
                  (tv-step s clauses (pe-result-step (specialize s clauses '(0 1 2)))))
                '("op" "qty" "src" "x0" "x1" "y0" "y1"))
  ;; The validator is compared on every int64 frame: an always-true validator is
  ;; rejected (the signature domain alone would make it look right).
  (define always (prog 'valid (prog-params valid) (prog-shape-in valid) 'o0 (block '() (list (bool #t)))))
  (check-equal? (diag (lambda () (tv-valid s always))) '("specialize" "translation-validation"))

  ;; M5: swapped select arms -> translation-validation.
  (define swapped (parameterize ([swap-select-arms? #t]) (specialize s clauses live)))
  (check-equal? (diag (lambda () (translation-validate s rows clauses live manifest (pe-result-step swapped)
                                                       (pe-result-valid swapped) (pe-result-erased swapped))))
                '("specialize" "translation-validation"))
  ;; M6: arithmetic hoisted above its guard passes TV1 (same mathematical
  ;; meaning) and is rejected by TV2 -> residual-range.
  (define hoisted (parameterize ([hoist-branch-binds? #t]) (specialize s clauses live)))
  (check-equal? (diag (lambda () (tv-step s clauses (pe-result-step hoisted)))) 'ok)
  (check-equal? (diag (lambda () (translation-validate s rows clauses live manifest (pe-result-step hoisted)
                                                       (pe-result-valid hoisted) (pe-result-erased hoisted))))
                '("specialize" "residual-range"))
  ;; A hand-built node that leaves int64 on a reachable path.
  (define overflow
    (prog 'step (prog-params step) (prog-shape-in step) (prog-shape-out step)
          (block (list (bind (list (param 'v1 'i64)) (prim-rhs 'add (list 'w5 'w6))))
                 (append (take (shape-leaves (prog-shape-in step)) 4) (list 'v1)))))
  (check-equal? (diag (lambda () (tv-range s overflow))) '("specialize" "residual-range"))

  ;; Manifest: an erased obligation that was never discharged is rejected, as is
  ;; one outside a live clause, and so are duplicate row names.
  (check-equal? (diag (lambda () (check-erased s rows live (remove* (list (car manifest)) manifest)
                                                (pe-result-erased r))))
                '("specialize" "erased-obligation"))
  (check-equal? (diag (lambda () (check-erased s rows live manifest (list (list 0 "array-index" "never")))))
                '("specialize" "erased-obligation"))
  (check-equal? (diag (lambda () (check-erased s rows live manifest (list (list 4 "array-index" "p")))))
                '("specialize" "erased-obligation"))
  (check-equal? (diag (lambda () (check-erased s rows live manifest (list (list #f "array-index" "p")))))
                '("specialize" "erased-obligation"))
  (check-equal? (diag (lambda () (check-erased s (list-set rows 1 (list-set (second rows) 0 "r0")) live manifest '())))
                '("specialize" "erased-obligation"))
  (check-equal? (diag (lambda () (check-erased s rows live manifest (pe-result-erased r)))) 'ok))
