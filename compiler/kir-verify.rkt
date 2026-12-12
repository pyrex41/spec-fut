#lang rosette
;; K-IR verification (G1-DESIGN §3.4). Trusted. Replaces the body of the old
;; checked-ledger (compiler.rkt:13-70 at 4fa3461), which compiler.rkt keeps as a
;; thin shim.
;;
;; For each transition row, in row order, inside current-transition and
;; with-diagnostics "core" "transition":
;;   1. check-protocol on the row's effects, emits judged against the ports (G2-29);
;;   2. sequent elaboration of the guard (under the domain), then of every state
;;      column in signature order (under domain /\ guard), each followed by the
;;      concrete-tree check;
;;   3. k-eval under D-sym with checking: every obligation of the AST walk is
;;      discharged under the explicit path (array-index, array-value,
;;      signed-range), in the same order as the old eval-core walk;
;;   4. the column's cells lie within its signature field's min/max (array-value);
;;   5. contracts over the signature's conserved field (conservation,
;;      total-supply, inductive-supply): the obligation plugin kir-contracts.rkt
;;      (G2-37, support class) builds them and this module's `oblige`
;;      discharges and records them, in the same order as before the move.
;;   6. (G2-15) a typed signature's wf_T over the next state (rule "wf"); it is
;;      assumed of the frame, whose domain must then be satisfiable. wf is an
;;      assume-guarantee: kir-sig accepts it from any caller (only elaborate-spec
;;      writes it; a user-written signature.wf is refused there), and it is safe
;;      because k-valid-state checks every wf conjunct of an incoming frame (the
;;      valid residual is TV'd against it, kir-tv "valid", and lowered to
;;      kir_valid/abi_valid), and step 6 obliges it of the next state.
;;   7. (G2-16) every O and E word expression: elaborated and evaluated like a
;;      guard, within its word's min/max (rule "output-value"), and output.wf
;;      over the row's O/E words (rule "wf"). The reject values are obliged
;;      output.wf once, before the rows.
;;   8. (G2-29) the effect obligations of the row's request slots (dry-run
;;      suppression, project scope): the plugin effect-sig.rkt (support class)
;;      builds them and this module's `oblige` discharges and records them.
;; Before the rows: parse-signature (kir-sig.rkt), then the signature's contract
;; rules (kir-contracts.rkt check-contracts!, G2-37), the effect ports
;; (effect-sig.rkt check-ports!, G2-29), then the compat aliases.
;; After every row is verified, tier-1 reachability (the guard is satisfiable in
;; the domain) gives the live ids.
;;
;; The rule list is an argument (Critic B3): this module knows no rule set. The
;; rules see the verification context through `rule-vars` (the symbolic
;; environment) and `rule-sig` (the signature).
(require racket/match
         "sequent.rkt" "diagnostics.rkt" "vc-scope.rkt" "protocol-rules.rkt"
         "kir-sig.rkt" "kir-interp.rkt" "kir-dom.rkt" "kir-contracts.rkt" "effect-sig.rkt"
         (only-in "spec-compat.rkt" check-spec-compat!))
(provide kir-verify rule-vars rule-sig concrete-tree?)

;; The guard applied to every elaborated AST before it is evaluated or
;; specialized (folded in from core.rkt at G2-04): rules must return concrete
;; trees of strings, exact integers, booleans and lists, never Rosette terms.
(define (concrete-tree? x)
  (and (concrete? x)
       (cond [(pair? x) (and (concrete-tree? (car x)) (concrete-tree? (cdr x)))]
             [else (or (null? x) (string? x) (exact-integer? x) (boolean? x))])))

;; Verification context visible to sequent rules while kir-verify runs.
;; rule-vars: state name -> list of symbolic cells; input name -> symbolic value.
;; rule-sig: the parsed signature (#f outside kir-verify).
(define rule-vars (make-parameter (hash)))
(define rule-sig (make-parameter #f))

;; spec: jsexpr with a required signature. rules: the sequent rules, in priority
;; order. -> (values clauses live manifest)
;;   clauses   (list id guard-ast column-ast ...) for EVERY row, in row order,
;;             columns in signature state order;
;;   live      ids of the rows whose guard is reachable, in row order;
;;   manifest  the discharged obligations (list transition rule expr), in order.
(define (kir-verify spec rules)
  (unless (eq? (current-bitwidth) #f)
    (error 'core "kir-verify requires (current-bitwidth #f), got ~s" (current-bitwidth)))
  (define s (parse-signature spec))
  (check-contracts! s (hash-ref spec 'transitions))
  (check-ports! s)
  ;; Deprecated top-level aliases (G2-07): reject-only, untrusted.
  (check-spec-compat! spec s)
  (define fields (sig-fields s))
  (define cells
    (for/list ([f fields])
      (for/list ([i (in-range (sig-field-len f))])
        (constant (string->symbol (format "~a~a" (sig-field-diag f) i)) integer?))))
  (define inputs
    (for/list ([name (sig-input-names s)]) (constant (string->symbol name) integer?)))
  ;; The selector is not in the environment: a guard or update that reads it is
  ;; rejected, as before.
  (define env
    (for/fold ([h (hash)])
              ([name (append (sig-state-names s) (sig-input-names s))]
               [v (append cells inputs)])
      (hash-set h name v)))
  (define model (sig-model s cells inputs))
  ;; G2-15: a typed signature's wf_T is assumed of the frame (and the domain must
  ;; be satisfiable), and obliged of every next state below.
  (define typed? (pair? (sig-wf s)))
  (define domain (if typed?
                     (apply && (sig-domain s cells (sig-inputs s) inputs) (k-wf D-sym/no-check s env #t))
                     (sig-domain s cells (sig-inputs s) inputs)))
  (when (and typed? (unsat? (fresh-vc (solve (assert domain)))))
    (error 'core "the signature's domain (bounds and wf) is empty"))
  (define derive (make-judgment rules))

  (define discharged '())
  (define (oblige path proposition source rule)
    (discharge path proposition source rule)
    (set! discharged (cons (list (current-transition) rule (~s source)) discharged)))
  (define D-check
    (dom (dom-lit D-sym/check) (dom-prim D-sym/check) (dom-if D-sym/check)
         (lambda (path prop source rule) (oblige path (prop) source rule))))

  ;; Elaborate, check the tree is concrete, evaluate with checking.
  (define (checked source sort path)
    (define ast (term-value (with-diagnostics "sequent" "elaborate" (~s source)
                              (fresh-vc (expect (derive path source 128) sort)))))
    (unless (concrete-tree? ast) (error 'core "expected a concrete expression tree"))
    (values ast (term-value (expect (fresh-vc (k-eval D-check s ast env path)) sort))))
  ;; A state column: an array expression over its own field, within its bounds.
  (define (column f source path)
    (define-values (ast arr) (checked source 'array path))
    (unless (equal? (kvec-field arr) f)
      (error 'core "update column ~s is not an expression over state field ~a"
             source (sig-field-name f)))
    (for ([v (kvec-cells arr)])
      (oblige path (<= (sig-field-min f) v (sig-field-max f)) source "array-value"))
    (values ast (kvec-cells arr)))
  (define (reachable? guard-ast)
    (not (unsat? (fresh-vc (solve (assert (&& domain (term-value (k-eval D-sym/no-check s guard-ast env #t)))))))))

  (define (out-wf ws path source)
    (define e (for/fold ([h env]) ([p (sig-tail s)] [w ws]) (hash-set h (sig-port-name p) w)))
    (for ([w (sig-out-wf s)]) (oblige path (term-value (k-eval D-sym/no-check s w e path)) source "wf")))
  (parameterize ([rule-vars env] [rule-sig s] [diagnostic-vars model])
    (out-wf (sig-tail-rejects s) domain 'reject)
    (define clauses
      (for/list ([row (hash-ref spec 'transitions)] [id (in-naturals)])
        (parameterize ([current-transition (sig-row-name s row)])
          (check-protocol (sig-row-effects s row) (sig-ports s))
          (with-diagnostics "core" "transition" (~s row)
            (define-values (g enabled?) (checked (sig-row-guard s row) 'bool domain))
            (define path (&& domain enabled?))
            (define next-asts
              (for/list ([f fields] [col (sig-row-columns s row)])
                (define-values (ast next) (column f (cdr col) path))
                (list (sig-field-name f) ast next)))
            (contract-obligations s env row path
                                  (for/list ([n next-asts]) (cons (first n) (third n))) oblige)
            (when typed?
              (define next (for/fold ([h env]) ([n next-asts]) (hash-set h (first n) (third n))))
              (for ([w (k-wf D-sym/no-check s next path)]) (oblige path w row "wf")))
            (define outs
              (for/list ([p (sig-tail s)] [o (sig-row-outs s row)])
                (define-values (ast v) (checked o 'int path))
                (oblige path (<= (sig-port-min p) v (sig-port-max p)) o "output-value")
                (cons ast v)))
            (out-wf (map cdr outs) path row)
            (effect-obligations s env (map cdr outs) path row oblige)
            (list* id g (append (map second next-asts) (map car outs)))))))
    (define live
      (for/list ([clause clauses] #:when (reachable? (second clause))) (first clause)))
    (values clauses live (reverse discharged))))
(module+ test
  ;; concrete-tree? unit tests (core.rkt's, until G2-04 folded it in here). They
  ;; need no rule set, so unlike the kir-verify tests (test-fixtures/
  ;; kir-verify-test.rkt) they can live here; the compiler and kir checks run them.
  (require rackunit)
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
  (check-false (concrete-tree? (vector 1 2))))
