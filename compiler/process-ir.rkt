#lang rosette
(require racket/match "sequent.rkt" "vc-scope.rkt")
(provide (all-defined-out))

;; The inductive data type is Nil | Cons Int List. A program consists of
;; named unary procedures, recursive list producers and one stateful fold.
;; A field is a statically indexed read of an immutable deployment array.
(struct program (fields functions stages finish) #:transparent)
(struct outcome (accepted state trace) #:transparent)
(define (input? x) (and (concrete? x) (exact-integer? x) (<= 0 x hi)))
(define (check-input xs initial)
  (unless (and (input? initial) (list? xs) (andmap input? xs))
    (error 'process "expected nonnegative int64 inputs")))

;; Require finite, immutable configuration and acyclic scalar calls. Recursion
;; is structural over the input list, never over arbitrary scalar procedures.
(define (check-source p)
  (match-define (program fields defs stages finish) p)
  (unless (and (list? fields) (andmap input? fields) (hash? defs) (immutable? defs)
               (concrete-data? stages) (concrete-data? finish))
    (error 'process "invalid source"))
  (define remaining 16384)
  (define (visit e stack)
    (set! remaining (sub1 remaining))
    (when (negative? remaining) (error 'process "source expansion limit"))
    (match e
      [(list 'call name arg)
       (when (member name stack) (error 'process "nonstructural recursion"))
       (visit arg stack)
       (define body (hash-ref defs name))
       (unless (concrete-data? body) (error 'process "invalid procedure"))
       (visit body (cons name stack))]
      [(? pair?) (for-each (lambda (v) (visit v stack)) e)]
      [_ (void)]))
  (visit stages '())
  (visit finish '()))
(define (scalar e x s fields defs [path #t] [proof? #f])
  (define (go a [p path]) (scalar a x s fields defs p proof?))
  (define (typed type v)
    (unless (type v) (error 'process "type error: ~s" e)) v)
  (define (num a) (typed integer? (go a)))
  (match e
    ['x x] ['s s]
    [(? exact-integer? n) (unless (<= lo n hi) (error 'literal "out of range")) n]
    [(? boolean? b) b]
    [(list 'field (? exact-nonnegative-integer? i)) (list-ref fields i)]
    [(list 'call name arg)
     (scalar (hash-ref defs name) (num arg) s fields defs path proof?)]
    [(list 'if c t f)
     (define b (typed boolean? (go c)))
     (if proof?
         (let ([a (go t (&& path b))] [d (go f (&& path (! b)))])
           (unless (equal? (integer? a) (integer? d)) (error 'if "branch type mismatch"))
           (if b a d))
         (if b (go t) (go f)))]
    [(list op a b)
     (define l (num a))
     (define r (num b))
     (define v (match op ['+ (+ l r)] ['- (- l r)] ['<= (<= l r)] ['= (= l r)] ['< (< l r)]))
     (when (and proof? (integer? v)) (discharge path (<= lo v hi) e))
     v]))

;; Reference evaluation materializes each producer independently.
(define (interpret p xs [initial 0])
  (check-input xs initial)
  (check-source p)
  (match-define (program fields defs stages finish) p)
  (define (run e x s) (scalar e x s fields defs))
  (define items
    (for/fold ([ys xs]) ([stage stages])
      (match stage
        [(list 'map e) (map (lambda (x) (run e x 0)) ys)]
        [(list 'filter e) (filter (lambda (x) (run e x 0)) ys)])))
  (let loop ([rest items] [state initial] [trace '()])
    (match rest
      ['() (outcome #t state trace)]
      [(cons x tail)
       (match-define (list 'fold guard update effects ...) finish)
       (if (run guard x state)
           (loop tail (run update x state)
                 (append trace (map (lambda (e) (run e x state)) effects)))
           (outcome #f state trace))])))

;; Independent one-cell semantics. For producers the accumulator is hidden.
;; For each head and state compare termination, next state and effect prefix.
(define (source-step p x s path)
  (match-define (program fields defs stages finish) p)
  (define (run e value state pc type)
    (define v (scalar e value state fields defs pc #t))
    (unless (type v) (error 'source "invalid sort ~s" e)) v)
  (define-values (last live)
    (for/fold ([v x] [pc path]) ([stage stages])
      (match stage
        [(list 'map e) (values (run e v 0 pc integer?) pc)]
        [(list 'filter e) (values v (&& pc (run e v 0 pc boolean?)))])))
  (match-define (list 'fold guard update effects ...) finish)
  (define ok (run guard last s live boolean?))
  (define commit (&& live ok))
  (define next (run update last s commit integer?))
  (define trace (map (lambda (e) (run e last s commit integer?)) effects))
  (outcome (=> live ok) (if commit next s) (if commit trace '())))

;; Residual grammar admits only structural recursion on the immediate tail.
;; No candidate can change the Nil case or consume an extra element.
(define (residual-step tree x s pc [check? #f])
  (define (run e type)
    (define v (scalar e x s '() (hash) pc check?))
    (unless (type v) (error 'residual "invalid sort ~s" e)) v)
  (match tree
    ['reject (outcome #f s '())]
    [(list 'recur update effects ...)
     (outcome #t (run update integer?) (map (lambda (e) (run e integer?)) effects))]
    [(list 'branch guard yes no)
     (define c (run guard boolean?))
     (if check?
         (let ([a (residual-step yes x s (&& pc c) #t)]
               [b (residual-step no x s (&& pc (! c)) #t)])
           (if c a b))
         (residual-step (if c yes no) x s pc))]))

(define (execute tree xs [initial 0])
  (check-input xs initial)
  (let loop ([ys xs] [s initial] [log '()])
    (if (null? ys) (outcome #t s log)
        (let ([r (residual-step tree (car ys) s #t)])
          (if (outcome-accepted r)
              (loop (cdr ys) (outcome-state r) (append log (outcome-trace r)))
              (outcome #f s log))))))

(define-symbolic head-value state-value integer?)
(define input-domain (&& (<= 0 head-value hi) (<= 0 state-value hi)))
(define (concrete-data? e)
  (and (concrete? e)
       (if (pair? e) (and (concrete-data? (car e)) (concrete-data? (cdr e)))
           (or (symbol? e) (boolean? e) (exact-integer? e) (null? e)))))
(define (validate p tree)
  (check-source p)
  (unless (concrete-data? tree) (error 'process "nonconcrete residual"))
  (parameterize ([diagnostic-vars (hash "x" head-value "s" state-value)])
    (define before (fresh-vc (source-step p head-value state-value input-domain)))
    (define after (fresh-vc (residual-step tree head-value state-value input-domain #t)))
    (discharge input-domain (<= 0 (outcome-state before) hi) tree "inductive-state")
    (discharge input-domain (equal? before after) tree "inductive-step")
    tree))
