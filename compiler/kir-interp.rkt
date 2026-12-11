#lang rosette
;; The K-IR interpreter (G1-DESIGN §3). Trusted: this module IS the definition of
;; K-IR's meaning. It is written once against a value domain D and run under
;; several domains (kir-dom.rkt): D-sym (Rosette terms, discharges obligations),
;; D-conc (concrete values, the oracle) and, from G1-09, D-pe (partial evaluation).
;;
;; Invariants (G1-DESIGN §3.1):
;;  I1  k-step evaluates ELABORATED clauses (id guard update_1 ... update_k) whose
;;      `and` is binary, never raw spec rows.
;;  I2  a transition's tag is its clause id (the original row index).
;;  I3  dispatch, guard, update and reject are defined here and nowhere else.
;;  I4  obligations are thunks; only a checking domain forces them.
;;  I5  paths are explicit values: `if` hands each branch thunk its own path
;;      (path /\ c, path /\ not c); nothing relies on Rosette's implicit vc.
;;
;; Binding-time discipline (checked by checks/check-kir-lint.rkt): a D-value is
;; opaque here. No host if/cond/when/unless/and/or/case may test one; branching on
;; a D-value goes through (dom-if D). Names, sorts, lengths and the AST are static.
;; This module must not depend on the residual IR or on the partial evaluator.
(require racket/match "sequent.rkt" "kir-sig.rkt" "prims.rkt")
(provide (struct-out dom) (struct-out kvec)
         k-eval k-transition k-step k-valid-state k-wf k-env)

;; lit:    host value -> D-value
;; prim:   (prim-name D-value ...) -> D-value, meaning from prims.rkt
;; if:     (path D-bool (path -> X) (path -> X)) -> X, X any static shape of D-values
;; oblige: (path (-> proposition) source rule) -> void
(struct dom (lit prim if oblige))

;; An array value: its signature state field (static) and its cells (D-values).
(struct kvec (field cells) #:transparent)

;; K-IR expression -> (term sort D-value); sort is 'int, 'bool or 'array (a kvec).
;; The nine forms of the old eval-core (core.rkt, deleted at G1-12), with
;; variable sorts taken from the signature and array limits from the signature's
;; per-field bounds, plus (G2-14, G2-DESIGN §2.3) the literal #f and the one new
;; form ["if", c, a, b]: c is evaluated, then (dom-if D) runs each arm as a thunk
;; under its own path, exactly like `and`, so a dead arm's obligations are
;; path-guarded (KM-14). The arms have the same sort: kir-rules' `if` rule
;; requires it of every elaborated AST (D-conc runs one arm and cannot see it).
(define (k-eval D s expr env path)
  (define (lit v) ((dom-lit D) v))
  (define (prim op . args) (apply (dom-prim D) op args))
  (define (oblige where prop rule) ((dom-oblige D) where prop expr rule))
  (define (child e sort [where path]) (term-value (expect (k-eval D s e env where) sort)))
  (define (index-in-range index len) (lambda () (<= 0 index (sub1 len))))
  (match expr
    [#t (term 'bool (lit #t))]
    [#f (term 'bool (lit #f))]
    [(? exact-integer? literal)
     (unless (<= 0 literal hi) (error 'core "invalid literal ~a" literal))
     (term 'int (lit literal))]
    [(? string? x)
     (match (sig-sort s x)
       ['array (term 'array (kvec (sig-field-ref s x) (hash-ref env x)))]
       ['int (term 'int (hash-ref env x))]
       [_ (error 'core "unknown variable ~s" x)])]
    [(list "get" arr idx)
     (define cells (kvec-cells (child arr 'array)))
     (define index (child idx 'int))
     (oblige path (index-in-range index (length cells)) "array-index")
     (term 'int (for/fold ([acc (lit 0)]) ([cell cells] [i (in-naturals)])
                  (prim 'select (prim 'eq index (lit i)) cell acc)))]
    [(list "set" arr idx val)
     (define array (child arr 'array))
     (define field (kvec-field array))
     (define cells (kvec-cells array))
     (define index (child idx 'int))
     (define value (child val 'int))
     (oblige path (index-in-range index (length cells)) "array-index")
     (oblige path (lambda () (<= (sig-field-min field) value (sig-field-max field))) "array-value")
     (term 'array (kvec field (for/list ([cell cells] [i (in-naturals)])
                                (prim 'select (prim 'eq index (lit i)) value cell))))]
    [(list "sum" arr)
     (define cells (kvec-cells (child arr 'array)))
     (define total (for/fold ([acc (car cells)]) ([cell (cdr cells)]) (prim 'add acc cell)))
     (oblige path (lambda () ((prim-pre 'add) total)) (prim-rule 'add))
     (term 'int total)]
    [(list "and" a b)
     (define left (child a 'bool))
     (term 'bool ((dom-if D) path left
                             (lambda (then-path) (child b 'bool then-path))
                             (lambda (else-path) (lit #f))))]
    [(list "if" cnd a b)
     (define test (child cnd 'bool))
     ((dom-if D) path test
                 (lambda (then-path) (k-eval D s a env then-path))
                 (lambda (else-path) (k-eval D s b env else-path)))]
    [(list (and op (or "+" "-")) a b)
     (define l (child a 'int))
     (define r (child b 'int))
     (define name (match op ["+" 'add] ["-" 'sub]))
     (define value (match op ["+" (prim 'add l r)] ["-" (prim 'sub l r)]))
     (oblige path (lambda () ((prim-pre name) value)) (prim-rule name))
     (term 'int value)]
    [(list (and op (or "=" "!=" ">" "<=")) a b)
     (define l (child a 'int))
     (define r (child b 'int))
     (term 'bool (match op
                   ["=" (prim 'eq l r)]
                   ["!=" (prim 'ne l r)]
                   [">" (prim 'gt l r)]
                   ["<=" (prim 'le l r)]))]
    [_ (error 'core "unknown K-IR form ~s" expr)]))

;; The state field an update column denotes, read from the AST alone: a column is
;; a state variable, nested `set`s over one, or an `if` whose arms denote the same one.
(define (column-root e)
  (match e
    [(? string? x) x]
    [(list "set" a _ _) (column-root a)]
    [(list "if" _ a b)
     (define root (column-root a))
     (unless (equal? root (column-root b))
       (error 'core "update column arms denote different state fields: ~s" e))
     root]
    [_ (error 'core "update column is not an array expression: ~s" e)]))

(define (state-of s env) (for/list ([name (sig-state-names s)]) (hash-ref env name)))

;; clause: (list id guard update_1 ... update_k out_1 ... out_p), updates in
;; signature state order, then one int expression per O and E word (G2-16; none
;; when undeclared). -> (list cells_1 ... cells_k tag o_1 ... o_p): the next state,
;; id and outputs when the guard holds, else the reject frame.
(define (k-transition D s clause env path)
  (match-define (list* id guard columns) clause)
  (define-values (updates outs) (split-at columns (length (sig-fields s))))
  (define names (sig-state-names s))
  (unless (equal? (map column-root updates) names)
    (error 'core "clause ~a updates ~s, expected one column per state field ~s"
           id (map column-root updates) names))
  (define g (term-value (expect (k-eval D s guard env path) 'bool)))
  ((dom-if D) path g
              (lambda (then-path)
                (append (for/list ([u updates])
                          (kvec-cells (term-value (expect (k-eval D s u env then-path) 'array))))
                        (list ((dom-lit D) id))
                        (for/list ([o outs]) (term-value (expect (k-eval D s o env then-path) 'int)))))
              (lambda (else-path) (reject-frame D s env))))

;; The unchanged state, the reject tag, and every O/E word's reject value.
(define (reject-frame D s env)
  (append (state-of s env) (map (dom-lit D) (cons (sig-reject s) (sig-tail-rejects s)))))

;; First clause whose id equals the selector; no match -> unchanged state and reject.
(define (k-step D s clauses env [path #t])
  (define selector (hash-ref env (sig-port-name (sig-selector s))))
  (let dispatch ([remaining clauses] [where path])
    (match remaining
      ['() (reject-frame D s env)]
      [(cons clause rest)
       ((dom-if D) where ((dom-prim D) 'eq selector ((dom-lit D) (first clause)))
                   (lambda (then-path) (k-transition D s clause env then-path))
                   (lambda (else-path) (dispatch rest else-path)))])))

;; G2-15: the signature's wf_T conjuncts (G2-DESIGN §2.2), each a K-IR bool
;; expression over the frame, evaluated in D. None for an untyped signature.
(define (k-wf D s env path)
  (for/list ([w (sig-wf s)]) (term-value (expect (k-eval D s w env path) 'bool))))

;; Every state cell lies within its signature bounds, and the frame satisfies wf.
(define (k-valid-state D s env [path #t])
  (define (lit v) ((dom-lit D) v))
  (define conjuncts
    (append (for*/list ([f (sig-fields s)]
                        [cell (hash-ref env (sig-field-name f))]
                        [c (list ((dom-prim D) 'le (lit (sig-field-min f)) cell)
                                 ((dom-prim D) 'le cell (lit (sig-field-max f))))])
              c)
            (k-wf D s env path)))
  (for/fold ([acc (lit #t)]) ([c (reverse conjuncts)])
    ((dom-if D) path c (lambda (then-path) acc) (lambda (else-path) (lit #f)))))

;; Builds an environment from the frame: state cells per field (signature order),
;; the selector value and the input values (signature order).
(define (k-env s fields selector inputs)
  (define names (sig-state-names s))
  (unless (= (length fields) (length names))
    (error 'core "expected ~a state fields, got ~a" (length names) (length fields)))
  (for ([f (sig-fields s)] [column fields])
    (unless (= (length column) (sig-field-len f))
      (error 'core "state field ~a has ~a cells, expected ~a"
             (sig-field-name f) (length column) (sig-field-len f))))
  (unless (= (length inputs) (length (sig-inputs s)))
    (error 'core "expected ~a inputs, got ~a" (length (sig-inputs s)) (length inputs)))
  (for/fold ([h (hash (sig-port-name (sig-selector s)) selector)])
            ([name (append names (sig-input-names s))] [v (append fields inputs)])
    (hash-set h name v)))

;; Tests: kir-dom.rkt's test submodule (it needs the domains, which require this
;; module); the spec-level checks live in test-fixtures/pe-differential.rkt (and
;; the G1-03 oracle goldens, through checks/oracle.rkt).
