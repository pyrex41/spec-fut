#lang racket
;; The ledger oracle I(S, d) (G1-06): the K-IR interpreter's k-step under the
;; concrete domain D-conc, over the elaborated clauses from checked-ledger. There
;; is no dispatch, guard or update logic here (G1-DESIGN I3); the seed-42 corpus
;; and the three output files are unchanged and pinned by checks/golden/ (G1-03).
(require json "../compiler/compiler.rkt" "../specs/ledger-policy.rkt"
         "../compiler/kir-sig.rkt" "../compiler/kir-interp.rkt" "../compiler/kir-dom.rkt"
         (only-in "../compiler/sequent.rkt" hi))
(define args (current-command-line-arguments))
(define spec (call-with-input-file (vector-ref args 0) read-json))
(define out (vector-ref args 1))
(define n (hash-ref spec 'accounts))
(define spec-sig (parse-signature spec))
(define clauses (checked-ledger spec rules))
(define (step b f e from to a)
  (k-step D-conc spec-sig clauses (k-env spec-sig (list b f) e (list from to a))))
(define (frame xs) (string-join (map number->string xs)))
(define (tuple xs) (format "{~a}" (string-join (map number->string xs) ",")))
(random-seed 42)
(define-values (inputs results terms)
  (values (open-output-file (build-path out "oracle-input") #:exists 'replace)
          (open-output-file (build-path out "oracle-expected") #:exists 'replace)
          (open-output-file (build-path out "oracle.terms") #:exists 'replace)))
(define-values (_balance _flags)
  (for/fold ([b (make-list n 0)] [f (make-list n 0)]) ([i (in-range 10000)])
    (define bs b)
    (define fs f)
    (define e (cond [(zero? i) 0] [(= i 1) 1] [(>= i 9980) (random 5)] [else (random 3)]))
    (define from (if (= i 1) 0 (- (random (+ n 2)) 1)))
    (define to (if (zero? i) 0 (- (random (+ n 2)) 1)))
    (define a (cond [(zero? i) hi] [(= i 1) (- hi 50)] [else (- (random 200) 50)]))
    ;; tail: the tag, then any O/E words (G2-16; none for the ledger, so the
    ;; three files are byte-identical to the goldens).
    (match-define (list* nb nf tail) (step bs fs e from to a))
    (fprintf inputs "~a~n" (frame (append bs fs (list e from to a))))
    (fprintf results "~a~n" (frame (append nb nf tail)))
    (fprintf terms "{~a,~a,~a,~a,~a,~a,{~a,~a,~a}}.~n"
             (tuple bs) (tuple fs) e from to a (tuple nb) (tuple nf) (string-join (map number->string tail) ","))
    (values nb nf)))
(close-output-port inputs)
(close-output-port results)
(close-output-port terms)
