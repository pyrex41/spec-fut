#lang rosette
(require racket/match racket/pretty "process-ir.rkt" "sequent.rkt" "vc-scope.rkt")
(provide specialize dispatch embeds? generalize (struct-out artifact) (all-from-out "process-ir.rkt"))

(struct artifact (source residual graph) #:transparent)

;; Coupling and diving on finite first-order terms.
(define (embeds? a b)
  (or (equal? a b)
      (and (pair? b)
           (or (and (pair? a) (equal? (car a) (car b))
                    (= (length a) (length b)) (andmap embeds? (cdr a) (cdr b)))
               (ormap (lambda (child) (embeds? a child)) (cdr b))))))
(define (generalize a b)
  (define holes (make-hash))
  (define (go l r)
    (cond [(equal? l r) l]
          [(and (pair? l) (pair? r) (equal? (car l) (car r)) (= (length l) (length r)))
           (cons (car l) (map go (cdr l) (cdr r)))]
          [else (hash-ref! holes (cons l r) (lambda () (list 'hole (hash-count holes))))]))
  (go a b))

;; Extensions may propose alternative scalar expressions. Only the original
;; interpreter and the residual validator decide equivalence.
(define-rule (identity-rule G derive) expr () => (term 'expr expr))

(define (specialize p #:fuel [fuel 4096] #:size [size 1024] #:rules [rules '()])
  (check-source p)
  (match-define (program fields defs stages finish) p)
  (define graph '())
  (define (record! . ev) (set! graph (cons ev graph)))
  (define derive (make-judgment (append rules (list identity-rule))))
  (let/ec fallback
    (define (stop why) (fallback (artifact p #f (list (list 'fallback why)))))
    (define (tick!)
      (when (<= fuel 0) (stop 'fuel))
      (set! fuel (sub1 fuel)))
    (define (measure e)
      (when (negative? size) (stop 'size))
      (set! size (sub1 size))
      (when (pair? e) (for-each measure e)))
    (define (truth prop path)
      (cond [(unsat? (fresh-vc (solve (assert (&& path (! prop))))) ) 'yes]
            [(unsat? (fresh-vc (solve (assert (&& path prop))))) 'no]
            [else 'both]))
    (define (split c path then otherwise tag)
      (tick!)
      (define prop (scalar c head-value state-value '() (hash)))
      (define choice (truth prop path))
      (record! 'split c choice)
      (case choice
        [(yes) (then path)] [(no) (otherwise path)]
        [else (list tag c (then (&& path prop)) (otherwise (&& path (! prop))))]))
    (define (inline e x s path)
      (tick!)
      (when (< size 0) (stop 'size))
      (define (go a) (inline a x s path))
      (match e
        ['x x] ['s s]
        [(list 'field i) (list-ref fields i)]
        [(list 'call name arg) (inline (hash-ref defs name) (go arg) s path)]
        [(list 'if c t f)
         (split (go c) path (lambda (pc) (inline t x s pc))
                (lambda (pc) (inline f x s pc)) 'if)]
        [(list op a b) (list op (go a) (go b))]
        [_ e]))
    (define (lower e x s path)
      (define raw (inline e x s path))
      (define result (term-value (expect (fresh-vc (derive path raw 64)) 'expr)))
      (unless (concrete-data? result) (error 'specialize "invalid syntax"))
      (measure result)
      result)
    (define memo (make-hash))
    (define (config s) (list 'run stages finish s))
    (define (drive-loop initial restart)
      (define root (config initial))
      (hash-set! memo root #t)
      (record! 'unfold root)
      (define (back next effects)
        (define child (config next))
        (cond [(hash-has-key? memo child) (record! 'fold child)]
              [(eq? initial 's) (record! 'fold root next)]
              [(embeds? root child)
               (define pattern (generalize root child))
               (record! 'whistle root child pattern)
               (match pattern
                 [(list 'run _ _ (list 'hole 0)) (restart 's)]
                 [_ (stop 'unsupported-generalization)])]
              [else
               ;; A non-growing but changed accumulator still has to be
               ;; abstracted for an entry point accepting arbitrary state.
               (record! 'widen root child)
               (restart 's)])
        (list* 'recur next effects))
      (let drive ([todo stages] [x 'x] [pc input-domain])
        (tick!)
        (match todo
          [(cons (list 'map e) more) (drive more (lower e x 0 pc) pc)]
          [(cons (list 'filter e) more)
           (split (lower e x 0 pc) pc (lambda (p) (drive more x p))
                  (lambda (_) (back initial '())) 'branch)]
          ['()
           (match-define (list 'fold guard step effects ...) finish)
           (split (lower guard x initial pc) pc
                  (lambda (p)
                    (back (lower step x initial p)
                          (map (lambda (e) (lower e x initial p)) effects)))
                  (lambda (_) 'reject) 'branch)])))
    (define slot
      (let/ec restart
        (drive-loop 0 restart)
        ;; Even a fixed initial point needs proof for arbitrary caller state.
        's))
    (define tree (drive-loop slot (lambda (_) (stop 'growth))))
    (measure tree)
    (artifact p (validate p tree) (reverse graph))))

(define (dispatch a p xs [initial 0])
  (if (and (artifact-residual a) (equal? p (artifact-source a)))
      (execute (artifact-residual a) xs initial)
      (interpret p xs initial)))
