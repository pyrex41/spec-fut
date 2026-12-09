#lang rosette
;; TEST-ONLY (G1-09). Differential test of the online partial evaluator
;; (compiler/kir-pe.rkt) on the shipped specs, v1 and v2:
;;
;;  (1) eval-res(specialize) = k-step under D-conc over ALL clauses (unpruned) on
;;      the real seed-42 10k oracle corpus. The corpus is regenerated here with
;;      k-step as the step function, exactly as checks/oracle.rkt does since
;;      G1-06, and bound to it: its oracle-input, oracle-expected and oracle.terms
;;      bytes must hash to the G1-03 golden pins (checks/golden/ledger-v{1,2}.sha256);
;;  (2) the same on a supplementary corpus with pinned seeds: random states with
;;      about half the accounts frozen, every row id plus unknown ids, indices in
;;      and out of range; the validator residual = k-valid-state on corpus states
;;      and on states outside the signature bounds;
;;  (3) residual-wf accepts both progs; two specializations print identically;
;;  (4) every erased obligation, named by its row, is one kir-verify discharged.
;;
;; Must-fail control (check owner, scratch copy): flip `control-swap-select-arms`
;; below to #t. The kir-pe test hook then swaps every emitted select's arms and
;; (1) must fail with "eval-res(specialize) = k-step on the 10k corpus".
;;
;; It imports nothing from eval-core, so it survives G1-12. It names ledger
;; fields, so it lives under test-fixtures/ (the kir-* modules stay app-neutral).
;; Never require it outside a `test` submodule.

(define control-swap-select-arms #f)

(module+ test
  (require rackunit json racket/runtime-path racket/list racket/string racket/file
           (only-in racket/base sha256-bytes) (only-in file/sha1 bytes->hex-string)
           (only-in "../compiler.rkt" kir-rules)
           (only-in "../sequent.rkt" hi)
           "../kir-sig.rkt" "../kir-interp.rkt" "../kir-dom.rkt" "../kir-verify.rkt"
           "../residual.rkt" "residual-reader.rkt" "../residual-eval.rkt" "../kir-pe.rkt" (submod "../kir-pe.rkt" test-hooks)
           (only-in "../../specs/ledger-policy.rkt" rules))
  (current-bitwidth #f)

  (define-runtime-path v1-path "../../specs/ledger.json")
  (define-runtime-path v2-path "../../specs/ledger-v2.json")
  (define-runtime-path v1-golden "../../checks/golden/ledger-v1.sha256")
  (define-runtime-path v2-golden "../../checks/golden/ledger-v2.sha256")

  ;; ---- Seed-42 corpus (checks/oracle.rkt), stepped by `step` -------------------
  (define (frame xs) (string-join (map number->string xs)))
  (define (tuple-text xs) (format "{~a}" (string-join (map number->string xs) ",")))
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
                         (tuple-text bs) (tuple-text fs) e from to a (tuple-text nb) (tuple-text nf) tag)
                (loop (add1 i) nb nf (cons (list bs fs e from to a) acc)))))))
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
  (define (load p) (call-with-input-file p read-json))

  (for ([spec-path (list v1-path v2-path)] [golden-path (list v1-golden v2-golden)])
    (define spec (load spec-path))
    (define label (path->string spec-path))
    (define s (parse-signature spec))
    (define n (hash-ref spec 'accounts))
    (define rows (hash-ref spec 'transitions))
    (define-values (clauses live manifest) (kir-verify spec (append rules kir-rules)))
    (check-equal? live (map first clauses) (format "~a: every row is live" label))
    (define live-clauses (filter (lambda (c) (memv (first c) live)) clauses))

    (define r (parameterize ([swap-select-arms? control-swap-select-arms]) (specialize s clauses live)))
    (define step-prog (pe-result-step r))
    (define valid-prog (pe-result-valid r))

    ;; (3) Well-formed and deterministic.
    (check-equal? (residual-wf step-prog) step-prog)
    (check-equal? (residual-wf valid-prog) valid-prog)
    (define again (parameterize ([swap-select-arms? control-swap-select-arms]) (specialize s clauses live)))
    (check-equal? (residual->string (pe-result-step again)) (residual->string step-prog)
                  (format "~a: two specializations print identically (step)" label))
    (check-equal? (residual->string (pe-result-valid again)) (residual->string valid-prog)
                  (format "~a: two specializations print identically (valid)" label))
    (check-equal? (string->residual (residual->string step-prog)) step-prog)

    ;; References: k-step over all clauses (unpruned) and k-valid-state, D-conc.
    (define (ref-step cls bs fs e from to a)
      (k-step D-conc s cls (k-env s (list bs fs) e (list from to a))))
    (define (flat out) (append (first out) (second out) (list (third out))))
    (define (words bs fs e from to a) (append bs fs (list e from to a)))
    (define (step-divergence corpus)
      (for/first ([row corpus]
                  #:unless (equal? (eval-res step-prog (apply words row))
                                   (flat (apply ref-step clauses row))))
        row))
    (define (valid-divergence states)
      (for/first ([st states]
                  #:unless (equal? (eval-res valid-prog (apply words st))
                                   (list (k-valid-state D-conc s (k-env s (list (first st) (second st))
                                                                        (third st) (drop st 3))))))
        st))

    ;; (1) The real 10k corpus, bound to the goldens.
    (define-values (corpus files)
      (oracle-corpus n (lambda (bs fs e from to a) (ref-step live-clauses bs fs e from to a))))
    (define golden (golden-hashes golden-path))
    (check-equal? (sort (hash-keys golden) string<?) '("oracle-expected" "oracle-input" "oracle.terms"))
    (for ([name (sort (hash-keys golden) string<?)])
      (check-equal? (sha256-hex (hash-ref files name)) (hash-ref golden name)
                    (format "~a: regenerated ~a matches the G1-03 golden" label name)))
    (check-equal? (length corpus) 10000)
    (check-false (step-divergence corpus)
                 (format "~a: eval-res(specialize) = k-step on the 10k corpus" label))
    (check-false (valid-divergence corpus)
                 (format "~a: eval-res(valid) = k-valid-state on the 10k corpus" label))

    ;; (2) Supplementary corpus, pinned seeds.
    (for ([seed '(9 2027)])
      (define extra
        (parameterize ([current-pseudo-random-generator (make-pseudo-random-generator)])
          (random-seed seed)
          (for/list ([_ (in-range 3000)])
            (define bs (for/list ([_ (in-range n)])
                         (case (random 4) [(0) 0] [(1) (random 300)] [(2) (- hi (random 300))] [else (random 100000)])))
            (define fs (for/list ([_ (in-range n)]) (random 2)))
            (define e (- (random (+ (length rows) 3)) 1))
            (define from (- (random (+ n 2)) 1))
            (define to (- (random (+ n 2)) 1))
            (define a (case (random 5) [(0) hi] [(1) (- (random 20) 10)] [else (random 400)]))
            (list bs fs e from to a))))
      (check-false (step-divergence extra)
                   (format "~a seed ~a: eval-res(specialize) = k-step on the supplementary corpus" label seed))
      (define off-bounds
        (parameterize ([current-pseudo-random-generator (make-pseudo-random-generator)])
          (random-seed seed)
          ;; Per field, a third of the cells sit just outside the field's bounds
          ;; (on each side the int64 range allows), the rest at or just above min.
          (define (cell f)
            (define lo (sig-field-min f))
            (define hi (sig-field-max f))
            (define options
              (append (if (> lo (+ int64-min 3)) (list (- lo 1 (random 3))) '())
                      (if (< hi (- int64-max 3)) (list (+ hi 1 (random 3))) '())
                      (list (+ lo (random 2)))))
            (if (zero? (random 3)) (list-ref options (random (length options))) (+ lo (random 2))))
          (for/list ([_ (in-range 1000)])
            (append (for/list ([f (sig-fields s)]) (for/list ([_ (in-range n)]) (cell f)))
                    (list 0 0 0 0)))))
      (check-true (> (length (filter (lambda (st) (not (k-valid-state D-conc s (k-env s (list (first st) (second st)) 0 '(0 0 0)))))
                                     off-bounds))
                     100)
                  "the off-bounds states include many invalid ones")
      (check-false (valid-divergence (append extra off-bounds))
                   (format "~a seed ~a: eval-res(valid) = k-valid-state, states in and out of bounds" label seed)))

    ;; (4) Erased obligations are discharged ones (by row name, rule, source).
    (define erased (pe-result-erased r))
    (check-true (pair? erased))
    (define discharged (for/hash ([m manifest]) (values m #t)))
    (check-false (for/first ([e erased]
                             #:unless (and (exact-integer? (first e))
                                           (hash-ref discharged
                                                     (list (sig-row-name s (list-ref rows (first e))) (second e) (third e))
                                                     #f)))
                   e)
                 (format "~a: erased obligations are a subset of the discharged manifest" label))
    (check-equal? (remove-duplicates (map first erased)) live
                  (format "~a: every live row erases obligations" label))))
