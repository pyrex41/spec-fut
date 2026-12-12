#lang rosette
;; The effects-column judgment (support class). A row's effects column is a token
;; program, judged in order:
;;   journal tokens (G1): (begin t) (journal-append t) (journal-sync t) (commit t) (abort t)
;;   SQL tokens (G2-29; G2-DESIGN §5.2.5, Critic C11, rev2 A4):
;;     (sql-begin t) (sql-commit t) (sql-rollback t)   a nested sql-begin is an inner
;;                                                     transaction (Laravel: a savepoint);
;;                                                     commit/rollback close the innermost
;;     (sql-savepoint n) (sql-release n) (sql-rollback-to n)   inside a transaction, on a
;;                                                     savepoint of the current level
;;   effect tokens: (emit port op phase), judged against the port's declared phase set
;;   (effect-sig.rkt validates the port records themselves):
;;     pre_tx        before any sql-begin
;;     in_tx         inside a transaction, the port's phase includes in_tx
;;     legacy_in_tx  inside a transaction, the port declares legacy_phase in_tx (EM-LP1)
;;     post_commit   only right after an OUTERMOST commit (the `outermost` predicate: the
;;                   commit leaves no transaction open), and never after a rollback of the
;;                   outermost transaction (post_commit effects are dropped on rollback;
;;                   EM-01, EM-07)
;;     post_handler  outside every transaction
;;     in_handler    anywhere in the handler
;;     worker        never in a request program
;; Every transaction is closed at the end of the program.
(require racket/match "sequent.rkt" "diagnostics.rkt")
(provide protocol-rules check-protocol default-effects outermost?)
(define default-effects '(("begin" "tx") ("journal-append" "tx") ("journal-sync" "tx") ("commit" "tx")))
(define (effect tokens) (term 'protocol tokens))
(define (advance g token allowed next)
  (define state (hash-ref g token 'absent))
  (unless (memq state allowed)
    (error 'protocol "token ~a in ~a; requires ~a" token state allowed))
  (effect (if next (hash-set g token next) (hash-remove g token))))
(define-rule (begin-tx G recur) (list 'begin token) ()
  => (advance G token '(absent) 'open))
(define-rule (append-tx G recur) (list 'journal-append token) ()
  => (advance G token '(open) 'appended))
(define-rule (sync-tx G recur) (list 'journal-sync token) ()
  => (advance G token '(appended) 'synced))
(define-rule (commit-tx G recur) (list 'commit token) ()
  => (advance G token '(synced) #f))
(define-rule (abort-tx G recur) (list 'abort token) ()
  => (advance G token '(open appended synced) #f))

;; SQL state, under the key 'sql: open transactions (innermost first), live
;; savepoints as (name . level), whether a transaction was ever begun, and
;; `committed`: the last token closing a transaction was an outermost commit.
(struct sql (stack sps begun committed) #:transparent)
(define sql0 (sql '() '() #f #f))
(define (sql-of g) (hash-ref g 'sql sql0))
(define (put g st) (effect (hash-set g 'sql st)))
(define (outermost? stack) (null? stack))
(define (close g t outcome)
  (match-define (sql stack sps begun _) (sql-of g))
  (unless (and (pair? stack) (equal? (car stack) t))
    (error 'protocol "~a ~a: not the innermost open transaction (open: ~a)" outcome t stack))
  (define rest (cdr stack))
  (put g (sql rest (filter (lambda (p) (<= (cdr p) (length rest))) sps) begun
              (and (eq? outcome 'sql-commit) (outermost? rest)))))
(define-rule (sql-begin-tx G recur) (list 'sql-begin t) ()
  => (match (sql-of G)
       [(sql stack sps _ _)
        (when (member t stack) (error 'protocol "sql-begin ~a: already open" t))
        (put G (sql (cons t stack) sps #t #f))]))
(define-rule (sql-commit-tx G recur) (list 'sql-commit t) () => (close G t 'sql-commit))
(define-rule (sql-rollback-tx G recur) (list 'sql-rollback t) () => (close G t 'sql-rollback))
(define (savepoint g n op)
  (match-define (sql stack sps begun committed) (sql-of g))
  (define live (assoc n sps))
  (cond [(null? stack) (error 'protocol "~a ~a outside a transaction" op n)]
        [(eq? op 'sql-savepoint)
         (when live (error 'protocol "sql-savepoint ~a: already live" n))
         (put g (sql stack (cons (cons n (length stack)) sps) begun committed))]
        [(not (and live (= (cdr live) (length stack))))
         (error 'protocol "~a ~a: no such savepoint at this level" op n)]
        [(eq? op 'sql-release) (put g (sql stack (remove live sps) begun committed))]
        [else (effect g)]))
(define-rule (sp-tx G recur) (list (and op (or 'sql-savepoint 'sql-release 'sql-rollback-to)) n) ()
  => (savepoint G n op))

;; (emit port op phase): ports are the signature's effects.ports records.
(define current-ports (make-parameter '()))
(define (phase-fail fmt . xs)
  (parameterize ([current-rule "effect-phase"]) (raise-diagnostic (apply format fmt xs))))
(define (emit g port op phase)
  (define p (findf (lambda (h) (equal? (hash-ref h 'name #f) port)) (current-ports)))
  (unless p (phase-fail "emit ~a: no such port" port))
  (unless (for/or ([o (hash-ref p 'ops '())]) (and (hash? o) (equal? (hash-ref o 'op #f) op)))
    (phase-fail "emit ~a ~a: no such op" port op))
  (match-define (sql stack _ begun committed) (sql-of g))
  (define declared (let ([ph (hash-ref p 'phase '())]) (if (list? ph) ph '())))
  (define (needs ok? why)
    (unless ok? (phase-fail "emit ~a ~a at ~a: ~a" port op phase why)))
  (case phase
    [("legacy_in_tx")
     (needs (pair? stack) "outside a transaction")
     ;; EM-LP1: the as-is in-transaction position only where the port declares it.
     (needs (equal? (hash-ref p 'legacy_phase #f) "in_tx") "the port declares no legacy_phase in_tx (EM-LP1)")]
    [("pre_tx" "in_tx" "post_commit" "post_handler" "in_handler")
     (needs (member phase declared) (format "not in the port's phase ~a" declared))
     (case phase
       [("pre_tx") (needs (not begun) "after a sql-begin")]
       [("in_tx") (needs (pair? stack) "outside a transaction")]
       ;; EM-01/EM-07: only right after an outermost commit.
       [("post_commit") (needs committed "not after an outermost commit (EM-01, EM-07)")]
       [("post_handler") (needs (null? stack) "inside a transaction")]
       [else (void)])]
    [("worker") (phase-fail "emit ~a ~a: worker effects never appear in a request program" port op)]
    [else (phase-fail "emit ~a ~a: unknown phase ~s" port op phase)])
  (effect g))
(define-rule (emit-tx G recur) (list 'emit port op phase) () => (emit G port op phase))

(define-rule (empty G recur) '() () => (effect G))
(define-rule (sequence G recur) (list head tail ...)
  ([first <- G head 'protocol] [rest <- (term-value first) tail 'protocol]) => rest)
(define protocol-rules
  (list begin-tx append-tx sync-tx commit-tx abort-tx sql-begin-tx sql-commit-tx sql-rollback-tx sp-tx
        emit-tx empty sequence))
(define (check-protocol program [ports '()])
  (with-diagnostics "protocol" "journal-discipline" (~s program)
    (define ops (for/list ([op program])
                  (match op
                    [(list action token) (list (if (string? action) (string->symbol action) action) token)]
                    [(list (or "emit" 'emit) port name phase) (list 'emit port name phase)]
                    [_ (error 'protocol "malformed effect token ~s" op)])))
    (define result (parameterize ([current-ports ports])
                     ((make-judgment protocol-rules) (hash) ops (+ 128 (* 2 (length ops))))))
    (define g (term-value result))
    (unless (and (zero? (hash-count (hash-remove g 'sql))) (null? (sql-stack (sql-of g))))
      (error 'protocol "unclosed transactions"))
    #t))
(module+ test
  (require rackunit)
  (check-true (check-protocol default-effects))
  (for ([bad '(((begin a) (commit a)) ((commit a)) ((begin a))
               ((begin a) (abort a) (abort a))
               ((begin a) (journal-append a) (journal-sync a) (journal-append a))
               ((begin a) (journal-append a) (journal-sync a) (commit a) (commit a)))])
    (check-exn exn:fail? (lambda () (check-protocol bad))))
  (check-true (check-protocol '((begin a) (begin b) (abort a) (journal-append b) (abort b))))

  ;; ---- G2-29: SQL tokens, savepoints, outermost, emit phases ----
  (define (port name phase #:legacy [legacy #f])
    (let ([h (hasheq 'name name 'kind "enqueue" 'ops (list (hasheq 'op "put" 'in "unit" 'out "unit")) 'phase phase)])
      (if legacy (hash-set h 'legacy_phase legacy) h)))
  (define ports (list (port "post" '("post_commit")) (port "legacy" '("post_commit") #:legacy "in_tx")
                      (port "pre" '("pre_tx")) (port "intx" '("in_tx")) (port "after" '("post_handler"))
                      (port "anywhere" '("in_handler")) (port "bg" '("worker"))))
  (define (ok? prog) (check-protocol prog ports))
  (define (rule-of prog)
    (with-handlers ([exn:diagnostic? (lambda (e) (hash-ref (exn:diagnostic-payload e) 'rule))]) (ok? prog) #f))
  (define (emit-at p ph) (list "emit" p "put" ph))
  ;; Nesting and savepoints.
  (check-true (ok? '(("sql-begin" "a") ("sql-begin" "b") ("sql-commit" "b") ("sql-commit" "a"))))
  (check-true (ok? '(("sql-begin" "a") ("sql-savepoint" "s") ("sql-rollback-to" "s") ("sql-release" "s") ("sql-commit" "a"))))
  (check-true (ok? '(("sql-begin" "a") ("sql-savepoint" "s") ("sql-commit" "a"))))
  (for ([bad '((("sql-begin" "a"))
               (("sql-commit" "a"))
               (("sql-begin" "a") ("sql-begin" "b") ("sql-commit" "a") ("sql-commit" "b"))
               (("sql-begin" "a") ("sql-begin" "a") ("sql-commit" "a") ("sql-commit" "a"))
               (("sql-savepoint" "s"))
               (("sql-begin" "a") ("sql-release" "s") ("sql-commit" "a"))
               (("sql-begin" "a") ("sql-savepoint" "s") ("sql-savepoint" "s") ("sql-commit" "a"))
               (("sql-begin" "a") ("sql-savepoint" "s") ("sql-begin" "b") ("sql-rollback-to" "s") ("sql-commit" "b") ("sql-commit" "a"))
               (("sql-begin" "a") ("sql-savepoint" "s") ("sql-commit" "a") ("sql-begin" "b") ("sql-release" "s") ("sql-commit" "b")))])
    (check-exn exn:fail? (lambda () (ok? bad)) (format "rejected: ~s" bad)))
  ;; post_commit right after the outermost commit is legal; also after another post_commit.
  (check-true (ok? (list '("sql-begin" "a") '("sql-commit" "a") (emit-at "post" "post_commit") (emit-at "post" "post_commit"))))
  (check-true (ok? (list '("sql-begin" "a") '("sql-begin" "b") '("sql-commit" "b") '("sql-commit" "a") (emit-at "post" "post_commit"))))
  ;; EM-01: a post_commit emit before the commit (no transaction yet) is rejected.
  (check-equal? (rule-of (list (emit-at "post" "post_commit") '("sql-begin" "a") '("sql-commit" "a"))) "effect-phase"
                "EM-01: post_commit before any commit must be rejected")
  (check-equal? (rule-of (list (emit-at "post" "post_commit"))) "effect-phase" "EM-01: post_commit with no commit must be rejected")
  (check-equal? (rule-of (list '("sql-begin" "a") (emit-at "post" "post_commit") '("sql-commit" "a"))) "effect-phase"
                "EM-01: post_commit inside the transaction must be rejected")
  ;; EM-07: a post_commit emit at an inner commit (outermost still open) is rejected.
  (check-equal? (rule-of (list '("sql-begin" "a") '("sql-begin" "b") '("sql-commit" "b") (emit-at "post" "post_commit") '("sql-commit" "a")))
                "effect-phase" "EM-07: post_commit at an inner commit must be rejected")
  ;; post_commit is dropped on rollback: after an outermost rollback it is rejected.
  (check-equal? (rule-of (list '("sql-begin" "a") '("sql-rollback" "a") (emit-at "post" "post_commit"))) "effect-phase")
  (check-equal? (rule-of (list '("sql-begin" "a") '("sql-commit" "a") '("sql-begin" "b") '("sql-rollback" "b") (emit-at "post" "post_commit")))
                "effect-phase")
  ;; EM-LP1 (Racket side): the in-tx position only where the port declares legacy_phase in_tx.
  (check-true (ok? (list '("sql-begin" "a") (emit-at "legacy" "legacy_in_tx") '("sql-commit" "a"))))
  (check-equal? (rule-of (list '("sql-begin" "a") (emit-at "post" "legacy_in_tx") '("sql-commit" "a"))) "effect-phase"
                "EM-LP1: an in-tx emit on a port without legacy_phase must be rejected")
  (check-equal? (rule-of (list (emit-at "legacy" "legacy_in_tx"))) "effect-phase")
  ;; in_tx needs the declared phase (legacy_phase alone is not phase in_tx) and an open tx.
  (check-true (ok? (list '("sql-begin" "a") (emit-at "intx" "in_tx") '("sql-commit" "a"))))
  (check-equal? (rule-of (list '("sql-begin" "a") (emit-at "legacy" "in_tx") '("sql-commit" "a"))) "effect-phase")
  (check-equal? (rule-of (list (emit-at "intx" "in_tx"))) "effect-phase")
  ;; pre_tx only before any sql-begin; post_handler outside every tx; worker never.
  (check-true (ok? (list (emit-at "pre" "pre_tx") '("sql-begin" "a") '("sql-commit" "a") (emit-at "after" "post_handler"))))
  (check-equal? (rule-of (list '("sql-begin" "a") '("sql-commit" "a") (emit-at "pre" "pre_tx"))) "effect-phase")
  (check-equal? (rule-of (list '("sql-begin" "a") (emit-at "after" "post_handler") '("sql-commit" "a"))) "effect-phase")
  (check-true (ok? (list '("sql-begin" "a") (emit-at "anywhere" "in_handler") '("sql-commit" "a") (emit-at "anywhere" "in_handler"))))
  (check-equal? (rule-of (list (emit-at "bg" "worker"))) "effect-phase")
  ;; Undeclared phase, unknown port or op, unknown phase spelling, malformed token.
  (check-equal? (rule-of (list (emit-at "pre" "post_handler"))) "effect-phase")
  (check-equal? (rule-of (list (emit-at "nope" "pre_tx"))) "effect-phase")
  (check-equal? (rule-of (list (list "emit" "pre" "get" "pre_tx"))) "effect-phase")
  (check-equal? (rule-of (list (emit-at "pre" "pre-tx"))) "effect-phase")
  (check-equal? (rule-of '(("emit" "pre" "put"))) "journal-discipline")
  ;; Without ports (G1 callers), any emit is rejected.
  (check-exn exn:fail? (lambda () (check-protocol (list (emit-at "pre" "pre_tx"))))))
