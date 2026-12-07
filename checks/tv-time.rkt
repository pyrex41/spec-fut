#lang racket
;; TV timing harness (G1-10, G1-DESIGN R10/R11). Not a check and not run by any
;; check: the check owner runs it once per SHA and keeps the output as evidence.
;;
;;   racket checks/tv-time.rkt <out-dir>
;;
;; Compiles specs/ledger.json, specs/ledger-v2.json and a synthetic 16-account
;; ledger (generated below from v1: index bounds 15, deposit overflow chain over
;; 16 cells) with compile-ledger into <out-dir>/{v1,v2,s16}, then prints one JSON
;; object with each compile's <out>/evidence/tv-time.json, the wall time of the
;; whole compile, and the v1+v2 TV total against the proposed 30 s budget
;; (informational: the budget is a proposal, not an assertion). The same object is
;; written to <out-dir>/tv-time-summary.json.
(require json racket/runtime-path "../compiler/compiler.rkt" "../specs/ledger-policy.rkt")
(define-runtime-path v1-path "../specs/ledger.json")
(define-runtime-path v2-path "../specs/ledger-v2.json")

(define hi 9223372036854775807)
(define (load p) (call-with-input-file p read-json))

;; v1 scaled to n accounts. Rows keep their contracts and effects.
(define (scaled spec n)
  (define top (sub1 n))
  (define (b i) (list "get" "balances" i))
  (define (headroom k) ; hi - b0 - ... - b(k-1)
    (for/fold ([e hi]) ([i (in-range k)]) (list "-" e (b i))))
  (define (in-range-of x) (list (list "<=" 0 x) (list "<=" x top)))
  (define guards
    (list (append (list "and") (in-range-of "to") (list '(">" "amount" 0))
                  (for/list ([i (in-range n)]) (list "<=" (b i) (headroom i)))
                  (list (list "<=" "amount" (headroom n))))
          (append (list "and") (in-range-of "from")
                  (list '("=" ("get" "frozen" "from") 0) '(">" "amount" 0)
                        '("<=" "amount" ("get" "balances" "from"))))
          (append (list "and") (in-range-of "from") (in-range-of "to")
                  (list '("!=" "from" "to") '("=" ("get" "frozen" "from") 0) '(">" "amount" 0)
                        '("<=" "amount" ("get" "balances" "from"))
                        (list "<=" "amount" (list "-" hi '("get" "balances" "to")))))
          (append (list "and") (in-range-of "from"))))
  (define rows (hash-ref spec 'transitions))
  (unless (= (length rows) 4) (error 'tv-time "expected the four v1 rows"))
  (define sig (hash-ref spec 'signature))
  (hash-set* spec
             'accounts n
             'module "ledger_s16"
             'signature (hash-set sig 'state (for/list ([f (hash-ref sig 'state)]) (hash-set f 'len n)))
             'transitions (for/list ([row rows] [g guards]) (list-set row 1 g))))

(define out (vector-ref (current-command-line-arguments) 0))
(define (run label spec)
  (define dir (build-path out label))
  (define t0 (current-inexact-milliseconds))
  ;; The module names check-ledger.sh passes as --module (s16 carries its own).
  (compile-ledger spec dir (hash-ref spec 'module "ledger_ref") rules)
  (define wall (inexact->exact (round (- (current-inexact-milliseconds) t0))))
  (define tt (call-with-input-file (build-path dir "evidence" "tv-time.json") read-json))
  (hash-set tt 'compile_wall_ms wall))
(define v1 (run "v1" (load v1-path)))
(define v2 (run "v2" (load v2-path)))
(define s16 (run "s16" (scaled (load v1-path) 16)))
(define tv-total (+ (hash-ref v1 'translation_validation_ms) (hash-ref v2 'translation_validation_ms)))
(define summary
  (hasheq 'v1 v1 'v2 v2 's16 s16
          'tv_v1_plus_v2_ms tv-total 'budget_ms 30000
          'within_budget (< tv-total 30000)))
(call-with-output-file (build-path out "tv-time-summary.json") #:exists 'replace
  (lambda (o) (write-json summary o) (newline o)))
(write-json summary)
(newline)
