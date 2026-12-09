#lang rosette
;; Contract obligation plugin (G2-37; G2-DESIGN §7.2 step 3, Critic C13).
;; Support class: trusted, reported separately from TCB-K (checks/tcb-report.sh).
;; Two parts, both moved verbatim (G2-37):
;;  - check-contracts!: the contract rules of the signature, out of kir-sig.rkt's
;;    parse-signature and check-rows! (stage "signature", rule "contract", same
;;    messages). kir-verify calls it right after parse-signature, before any
;;    other check. kir-sig cannot call it: kir-sig is in the emitters' import
;;    closure (checks/check-emitter-purity.rkt), this module is not. The
;;    accessors sig-conserved and sig-contract-coefficient moved with it.
;;  - contract-obligations: out of kir-verify.rkt, which calls it once per
;;    transition row, after the row's array-value obligations, inside the row's
;;    own current-transition and diagnostic context. It adds no diagnostics or
;;    parameters of its own, so the rule names, the obligation order, the
;;    manifest and the counterexample model are those of kir-verify before the
;;    move.
;;
;; Contracts over the signature's conserved field, from the signature's contract
;; table (Reuben §7.4): with k the row's contract coefficient and d the field's
;; delta input,
;;   conservation      sum(field') = sum(field) + k * d
;;   total-supply      (only when k > 0) sum(field') stays in the sum range
;;   inductive-supply  sum(field') stays in the sum range, assuming the old sum
;;                     does
;; The sum range is [max(int64-min, len*min), int64-max]. Nothing is obliged when
;; no field is conserved.
;;
;; The plugin only builds propositions: every one goes to the caller's `oblige`
;; (path proposition source rule), which discharges it with sequent.rkt
;; `discharge` and records it in the manifest. Dropping one is caught by
;; checks/check-mutations.rkt (the from = to transfer case must fail with rule
;; "conservation").
(require (only-in "sequent.rkt" lo hi)
         "kir-sig.rkt" "diagnostics.rkt")
(provide check-contracts! sig-conserved sig-contract-coefficient contract-obligations)

(define (fail rule fmt . args)
  (parameterize ([current-stage "signature"] [current-rule rule])
    (raise-diagnostic (apply format fmt args))))

;; s: the parsed signature; rows: the spec's transitions (already checked by
;; parse-signature to be signature-sized rows with string names).
(define (check-contracts! s rows)
  ;; Conserved field: at most one (a row has a single contract column); its
  ;; delta is a declared input.
  (define conserved (filter sig-field-delta (sig-fields s)))
  (when (> (length conserved) 1)
    (fail "contract" "at most one state field may be conserved"))
  (for ([f conserved])
    (unless (member (sig-field-delta f) (sig-input-names s))
      (fail "contract" "conserved delta ~s of ~s is not a declared input"
            (sig-field-delta f) (sig-field-name f))))
  ;; Contract table: name -> integer coefficient.
  (define ctab (sig-contracts s))
  (when (zero? (hash-count ctab)) (fail "contract" "signature.contracts must not be empty"))
  (for ([k (in-list (sort (hash-keys ctab) symbol<?))])
    (define name (symbol->string k))
    (define coef (hash-ref ctab k))
    (unless (and (exact-integer? coef) (<= -64 coef 64))
      (fail "contract" "contract ~s coefficient must be an integer in -64..64, got ~s" name coef))
    (when (and (null? conserved) (not (zero? coef)))
      (fail "contract" "contract ~s has coefficient ~a but no state field is conserved" name coef)))
  (for ([row rows] [i (in-naturals)])
    (unless (contract-coefficient s (sig-row-contract s row))
      (fail "contract" "transition ~a contract ~s is not in signature.contracts"
            i (sig-row-contract s row)))))

(define (sig-conserved s) (findf sig-field-delta (sig-fields s)))
;; #f when name is not a contract of the table (only strings name contracts).
(define (contract-coefficient s name)
  (and (string? name) (hash-ref (sig-contracts s) (string->symbol name) #f)))
(define (sig-contract-coefficient s name)
  (or (contract-coefficient s name) (error 'kir-contracts "unknown contract ~s" name)))

;; s: the parsed signature. env: state name -> symbolic cells, input name ->
;; symbolic value (kir-verify's environment). row: the transition row. path: the
;; row's path condition (domain /\ guard). next: alist state name -> post-state
;; cells. oblige: (path proposition source rule) -> any.
(define (contract-obligations s env row path next oblige)
  (define conserved (sig-conserved s))
  (when conserved
    (let ()
      (define name (sig-field-name conserved))
      (define source (sig-row-column s row name))
      (define k (sig-contract-coefficient s (sig-row-contract s row)))
      (define old (apply + (hash-ref env name)))
      (define total (apply + (cdr (assoc name next))))
      (define sum-lo (max lo (* (sig-field-len conserved) (sig-field-min conserved))))
      (define sum-hi hi)
      (define expected (+ old (* k (hash-ref env (sig-field-delta conserved)))))
      (oblige path (= total expected) source "conservation")
      (when (positive? k)
        (oblige path (<= sum-lo total sum-hi) source "total-supply"))
      ;; The sum is inductive from its initial value even though this local
      ;; proof domain also admits independently valid cells whose sum is out of
      ;; range; old >= sum-lo already follows from the domain.
      (oblige (&& path (<= old sum-hi)) (<= sum-lo total sum-hi) source "inductive-supply"))))

(module+ test
  ;; The plugin with a recording `oblige`: which rules it emits, in which order,
  ;; for k > 0, k = 0, k < 0 and no conserved field. Neutral names. The proofs
  ;; themselves are exercised through kir-verify (test-fixtures/kir-verify-test.rkt)
  ;; and checks/check-mutations.rkt.
  (require rackunit racket/list)
  (current-bitwidth #f)
  (define (signature conserved?)
    (hasheq 'state (list (let ([h (hasheq 'name "xs" 'len 2 'min 0 'max 1000 'diag "x")])
                           (if conserved? (hash-set h 'conserved (hasheq 'delta "qty")) h)))
            'selector (hasheq 'name "op")
            'input (list (hasheq 'name "qty"))
            'output (hasheq 'tag (hasheq 'reject -1))
            'contracts (if conserved? (hasheq 'keep 0 'grow 1 'shrink -1) (hasheq 'keep 0))))
  (define-symbolic x0 x1 qty integer?)
  (define env (hash "xs" (list x0 x1) "qty" qty))
  (define (rules-of conserved? contract)
    (define s (parse-signature (hasheq 'signature (signature conserved?)
                                       'transitions (list (list "r" #t "xs" contract '())))))
    (define row (list "r" #t "xs" contract '()))
    (define seen '())
    (contract-obligations s env row #t (list (cons "xs" (list x0 x1)))
                          (lambda (path prop source rule)
                            (check-equal? source "xs")
                            (set! seen (cons rule seen))))
    (reverse seen))
  (check-equal? (rules-of #t "grow") '("conservation" "total-supply" "inductive-supply"))
  (check-equal? (rules-of #t "keep") '("conservation" "inductive-supply"))
  (check-equal? (rules-of #t "shrink") '("conservation" "inductive-supply"))
  (check-equal? (rules-of #f "keep") '())

  ;; check-contracts! and the accessors (moved with the rules from kir-sig.rkt's
  ;; tests, G2-37): the same signature, rows and rejections, through
  ;; parse-signature then check-contracts! as kir-verify runs them.
  (define (field name diag [extra (hasheq)])
    (for/fold ([h (hasheq 'name name 'len 2 'min 0 'max 7 'diag diag)])
              ([(k v) (in-hash extra)])
      (hash-set h k v)))
  (define base-sig
    (hasheq 'state (list (field "xs" "x" (hasheq 'conserved (hasheq 'delta "qty")))
                         (field "ys" "y" (hasheq 'max 1)))
            'selector (hasheq 'name "op")
            'input (list (hasheq 'name "src") (hasheq 'name "qty"))
            'output (hasheq 'tag (hasheq 'reject -1))
            'contracts (hasheq 'keep 0 'grow 1 'shrink -1)))
  (define base-rows
    (list (list "inc" #t '("set" "xs" "src" 1) "ys" "grow" '())
          (list "nop" #t "xs" "ys" "keep" '())))
  (define (spec [s base-sig] #:rows [rows base-rows])
    (hasheq 'transitions rows 'signature s))
  (define (sig-set path v [s base-sig])
    (if (null? (cdr path)) (hash-set s (car path) v)
        (hash-set s (car path) (sig-set (cdr path) v (hash-ref s (car path))))))
  (define (state-set i k v)
    (hash-set base-sig 'state (list-update (hash-ref base-sig 'state) i (lambda (h) (hash-set h k v)))))
  (define (checked sp)
    (define s (parse-signature sp))
    (check-contracts! s (hash-ref sp 'transitions))
    s)
  (define-syntax-rule (rejects expected body)
    (check-exn (lambda (e) (and (exn:diagnostic? e)
                                (equal? (hash-ref (exn:diagnostic-payload e) 'stage) "signature")
                                (equal? (hash-ref (exn:diagnostic-payload e) 'rule) expected)))
               (lambda () body)))
  (define cs (checked (spec)))
  (check-equal? (sig-field-name (sig-conserved cs)) "xs")
  (check-equal? (sig-field-delta (sig-conserved cs)) "qty")
  (check-equal? (for/list ([c '("grow" "keep" "shrink")]) (sig-contract-coefficient cs c)) '(1 0 -1))
  (check-equal? (sig-contract-coefficient cs "shrink") -1)
  (check-exn exn:fail? (lambda () (sig-contract-coefficient cs "steal")))
  ;; Contracts: rows use declared names; coefficients are small integers;
  ;; the conserved delta is an input; nonzero coefficients need a conserved field.
  (rejects "contract" (checked (spec #:rows (list (list "nop" #t "xs" "ys" "steal" '())))))
  (rejects "contract" (checked (spec #:rows (list (list "nop" #t "xs" "ys" 7 '())))))
  (rejects "contract" (checked (spec (sig-set '(contracts grow) 1.5))))
  (rejects "contract" (checked (spec (sig-set '(contracts grow) 65))))
  (rejects "contract" (checked (spec (sig-set '(contracts) (hasheq)))))
  (rejects "contract" (checked (spec (state-set 0 'conserved (hasheq 'delta "op")))))
  (rejects "contract" (checked (spec (state-set 1 'conserved (hasheq 'delta "qty")))))
  (check-not-exn (lambda () (checked
                             (spec (sig-set '(contracts) (hasheq 'keep 0)
                                            (hash-set base-sig 'state
                                                      (list (field "xs" "x") (field "ys" "y"))))
                                   #:rows (list (list "nop" #t "xs" "ys" "keep" '()))))))
  (check-false (sig-conserved (checked
                               (spec (sig-set '(contracts) (hasheq 'keep 0)
                                              (hash-set base-sig 'state
                                                        (list (field "xs" "x") (field "ys" "y"))))
                                     #:rows (list (list "nop" #t "xs" "ys" "keep" '()))))))
  (rejects "contract" (checked
                       (spec (hash-set base-sig 'state (list (field "xs" "x") (field "ys" "y")))
                             #:rows (list (list "nop" #t "xs" "ys" "keep" '()))))))
