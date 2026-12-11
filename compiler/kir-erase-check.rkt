#lang rosette
;; Trusted erasure check (G2-15; G2-DESIGN §2.2, §2.5). For every type the
;; elaborator erases (compiler/kir-rules.rkt, support), it receives
;; (words wf enc dec gen) and discharges, with sequent.rkt `discharge`:
;;   1. round trip    forall w in D. enc(dec(w)) = w, and forall v. dec(enc(v)) = v;
;;   2. canonical     forall w1 w2 in D. dec(w1) = dec(w2) => w1 = w2, so word
;;                    equality is value equality (TV1 and the oracle rely on it);
;;   3. domain        every word's bounds lie in int64, and forall v. enc(v) in D,
;;                    so every value is a frame the residual and the C ABI admit.
;; D is the erased domain: each word within its (lo hi) and every wf conjunct.
;; The wf conjuncts are K-IR bool expressions, evaluated here by kir-interp's
;; k-eval, the same meaning kir-verify assumes and obliges and k-valid-state checks.
;; gen gives a symbolic value of the type and its precondition.
(require racket/match "sequent.rkt" "kir-sig.rkt" "kir-interp.rkt" "kir-dom.rkt")
(provide (struct-out erasure) erase-check)

;; name: for diagnostics. words: list of (lo hi). wf: list of word expressions ->
;; list of K-IR bool conjuncts. enc: value -> words. dec: words -> value.
;; gen: -> (values value precondition).
(struct erasure (name words wf enc dec gen))

(define (erase-check e)
  (match-define (erasure name words wf enc dec gen) e)
  (define names (for/list ([k (in-range (length words))]) (format "w~a" k)))
  (define s (parse-signature
             (hasheq 'transitions '()
                     'signature (hasheq 'state (list (hasheq 'name "z" 'len 1 'min 0 'max 0 'diag "z"))
                                        'selector (hasheq 'name "sel") 'input (for/list ([x names]) (hasheq 'name x))
                                        'output (hasheq 'tag (hasheq 'reject -1)) 'contracts (hasheq)))))
  (define (in-d ws)
    (define env (for/fold ([h (hash "z" '(0))]) ([x names] [w ws]) (hash-set h x w)))
    (apply && (append (for/list ([w ws] [b words]) (&& (<= (first b) w) (<= w (second b))))
                      (for/list ([c (wf names)]) (term-value (expect (k-eval D-sym/no-check s c env #t) 'bool))))))
  (define (fresh) (for/list ([_ words]) (define-symbolic* w integer?) w))
  (define (ob gamma prop rule) (discharge gamma prop (list 'erase name) rule))
  (for ([b words])
    (unless (<= int64-min (first b) (second b) int64-max)
      (ob #t #f "erase-domain")))
  ;; enc, dec and gen must be total: evaluated with an empty vc, no path may assert.
  (define (pure thunk)
    (define r (with-vc vc-true (thunk)))
    (when (failed? r) (raise (result-value r)))
    (unless (vc-true? (result-state r)) (error 'kir-erase-check "~a: enc/dec/gen fail on some path" name))
    (result-value r))
  (define w1 (fresh))
  (define w2 (fresh))
  (match-define (list v pre) (pure (lambda () (call-with-values gen list))))
  ;; Not vacuous: D and gen's precondition are satisfiable, else every
  ;; obligation below would hold trivially.
  (unless (sat? (solve (assert (in-d (fresh))))) (ob #t #f "erase-domain"))
  (unless (sat? (solve (assert pre))) (ob #t #f "erase-domain"))
  (ob (in-d w1) (pure (lambda () (equal? (enc (dec w1)) w1))) "erase-round-trip")
  (ob pre (pure (lambda () (equal? (dec (enc v)) v))) "erase-round-trip")
  ;; Implied by the w->v->w round trip on D (dec is then injective on D); kept
  ;; as the stated property TV1 and the oracle rely on.
  (ob (&& (in-d w1) (in-d w2) (pure (lambda () (equal? (dec w1) (dec w2))))) (equal? w1 w2) "erase-canonical")
  (ob pre (in-d (pure (lambda () (enc v)))) "erase-domain"))

;; ---- Tests (neutral, hand-built erasures; the elaborator's types are checked in
;; kir-rules.rkt's tests and by every kir-compile of a typed spec) ----
(module+ test
  (require rackunit "diagnostics.rkt")
  (current-bitwidth #f)
  (struct present (v) #:transparent)
  ;; option of 0..9: tag word, payload word; absent => payload 0.
  (define (opt #:enc-none [none '(0 0)] #:wf [wf? #t] #:gen-pre [gen-pre (lambda (x) (&& (<= 0 x) (<= x 9)))])
    (erasure "opt" '((0 1) (0 9))
             (lambda (ws) (if wf? (list (list "if" (list "=" (car ws) 1) #t (list "=" (cadr ws) 0))) '()))
             (lambda (v) (for/all ([v v]) (if (present? v) (list 1 (present-v v)) none)))
             (lambda (ws) (if (= (car ws) 1) (present (cadr ws)) 'none))
             (lambda () (define-symbolic* b boolean?) (define-symbolic* x integer?)
               (values (if b (present x) 'none) (=> b (gen-pre x))))))
  (define-syntax-rule (fails expected body)
    (check-exn (lambda (e) (and (exn:diagnostic? e) (equal? (hash-ref (exn:diagnostic-payload e) 'rule) expected)))
               (lambda () body)))
  (check-not-exn (lambda () (erase-check (opt))))
  ;; KM-17's shape: an encoder that leaves a nonzero inactive slot.
  (fails "erase-round-trip" (erase-check (opt #:enc-none '(0 7))))
  ;; wf without the canonical-slot conjunct: two words decode to one value.
  (fails "erase-round-trip" (erase-check (opt #:wf #f)))
  ;; A value whose words leave the declared bounds (payload 10).
  (fails "erase-domain" (erase-check (opt #:gen-pre (lambda (x) (&& (<= 0 x) (<= x 10))))))
  ;; Vacuity: an empty domain (wf #f) or an unsatisfiable gen precondition.
  (define (one #:wf [wf '()] #:pre [pre #t])
    (erasure "one" '((0 9)) (lambda (ws) wf) (lambda (v) (list v)) car
             (lambda () (define-symbolic* x integer?) (values x (&& pre (<= 0 x) (<= x 9))))))
  (check-not-exn (lambda () (erase-check (one))))
  (fails "erase-domain" (erase-check (one #:wf '(#f))))
  (fails "erase-domain" (erase-check (one #:pre #f)))
  ;; Bounds outside int64.
  (fails "erase-domain" (erase-check (erasure "wide" (list (list 0 (expt 2 63))) (lambda (ws) '())
                                              (lambda (v) (list v)) car
                                              (lambda () (define-symbolic* x integer?) (values x (&& (<= 0 x) (<= x 1))))))))
