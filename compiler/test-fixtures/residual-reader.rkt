#lang racket/base
;; TEST-ONLY fixture (G2-04; MAP-CODE §4: moved out of the trusted residual.rkt).
;; The reader for residual.rkt's stable print: sexp->prog and string->residual.
;; No compile path reads a residual back (the emitters take the in-memory
;; program, and the .rir artifact is written, never parsed), so only tests use
;; it: its own round-trip tests below (residual.rkt's until G2-04), kir-pe.rkt's
;; tests, and the shipped-spec fixtures (erl-lower-test, pe-differential,
;; tv-test). Every program it builds goes through residual-wf. Never require it
;; outside a `test` submodule.
(require racket/match "../residual.rkt")
(provide sexp->prog string->residual)

(define (wf-fail fmt . args) (error 'residual-wf (apply format fmt args)))

(define (sexp->prog s)
  (define (bad x) (wf-fail "unknown-node ~s" x))
  (define (typed x) (match x [(list n ': t) (param n t)] [_ (bad x)]))
  (define (shape x) (match x [(list 'tuple xs ...) (tuple (map shape xs))] [(? symbol?) x] [_ (bad x)]))
  (define (atom x) (match x [(list 'i64 n) (i64 n)] [(list 'bool b) (bool b)] [(? symbol?) x] [_ (bad x)]))
  (define (blk x) (match x [(list 'block (list bs ...) (list as ...)) (block (map bnd bs) (map atom as))] [_ (bad x)]))
  (define (rhs x)
    (match x
      [(list 'prim op as ...) (prim-rhs op (map atom as))]
      [(list 'if c t e) (if-rhs (atom c) (blk t) (blk e))]
      [_ (bad x)]))
  (define (bnd x) (match x [(list 'bind (list vs ...) r) (bind (map typed vs) (rhs r))] [_ (bad x)]))
  (match s
    [(list 'prog name (list ps ...) si so b) (residual-wf (prog name (map typed ps) (shape si) (shape so) (blk b)))]
    [_ (bad s)]))

(define (string->residual str)
  (define in (open-input-string str))
  (define datum (parameterize ([read-accept-reader #f] [read-accept-lang #f]) (read in)))
  (unless (eof-object? (parameterize ([read-accept-reader #f] [read-accept-lang #f]) (read in)))
    (wf-fail "trailing-datum"))
  (sexp->prog datum))

(module+ test
  ;; The round trip over residual.rkt's examples: parse(print p) = p, print is a
  ;; fixed point, and sexp->prog inverts prog->sexp; the reader fails closed.
  (require rackunit (only-in (submod "../residual.rkt" test) step tiny))
  (for ([p (list step tiny)])
    (define s (residual->string p))
    (check-equal? (string->residual s) p)
    (check-equal? (residual->string (string->residual s)) s)
    (check-equal? (sexp->prog (prog->sexp p)) p))
  (check-exn #rx"unknown-node" (lambda () (sexp->prog '(prog f ((x : i64)) x o (block ((bind ((r : i64)) (call add x x))) (r))))))
  (check-exn #rx"unknown-op mul" (lambda () (string->residual "(prog f ((x : i64)) x o (block ((bind ((r : i64)) (prim mul x x))) (r)))")))
  (check-exn #rx"trailing-datum" (lambda () (string->residual (string-append (residual->string tiny) " x")))))
