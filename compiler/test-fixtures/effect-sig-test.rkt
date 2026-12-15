#lang rosette
;; TEST-ONLY (G2-29). Tests of compiler/effect-sig.rkt that need kir-verify and the
;; elaborator, or dsl-read: kir-rules requires kir-verify, which requires effect-sig
;; (a load cycle for effect-sig's own test submodule; the kir-verify-test.rkt pattern).
;;  - the sample ports compiler/test-fixtures/ports-sample.json validate, and record
;;    the legacy application's Issue::modify() as an external participant on the fg:issue-seq lock;
;;  - ports-sample.g2s.shen (dsl-read S-IR, effect-sig sir->ports) gives the same records;
;;  - the ports and lock of the spec source specs/c7-shaped.g2s.shen validate;
;;  - EM-04 (project scope) and EM-05 (dry-run suppression), the per-row obligations,
;;    on an elaborated spec through kir-verify.
;; Never require this module outside a `test` submodule.
(module+ test
  (require rackunit json racket/runtime-path
           "../effect-sig.rkt" "../kir-verify.rkt" "../kir-rules.rkt" "../diagnostics.rkt"
           (only-in "../lang/dsl-read.rkt" dsl-read-file sir-module-forms))
  (current-bitwidth #f)
  (define-runtime-path sample-json "ports-sample.json")
  (define-runtime-path sample-dsl "ports-sample.g2s.shen")
  (define-runtime-path c7 "../../specs/c7-shaped.g2s.shen")
  (define (diag thunk)
    (with-handlers ([exn:diagnostic? exn:diagnostic-payload]) (thunk) #f))

  ;; The sample validates.
  (define sample (call-with-input-file sample-json read-json))
  (check-true (check-port-records (hash-ref sample 'ports)))
  (check-true (check-locks (hash-ref sample 'locks)))
  (check-equal? (length (hash-ref sample 'ports)) 5)
  (check-equal? (for/list ([p (hash-ref sample 'ports)]) (hash-ref p 'kind))
                '("control_read" "control_read" "consume_decide" "append" "enqueue"))
  ;; ... and records the external lock participant, handed to G2E (Critic C2).
  (define lock (car (hash-ref sample 'locks)))
  (check-equal? (list (hash-ref lock 'template) (hash-ref lock 'scope)) '("fg:issue-seq:%d" "server"))
  (check-equal? (hash-ref lock 'participants)
                (list (hasheq 'role "external" 'system "legacy_app" 'site "Issue::modify()" 'handed_to "g2e")))

  ;; The DSL authoring of the sample gives exactly the JSON records.
  (define from-dsl (sir->ports (sir-module-forms (dsl-read-file sample-dsl))))
  (check-equal? (hash-ref from-dsl 'ports) (hash-ref sample 'ports))
  (check-equal? (hash-ref from-dsl 'locks) (hash-ref sample 'locks))

  ;; The spec source's ports and lock validate (no rule here rejects specs/c7-shaped.g2s.shen).
  (define c7-ports (sir->ports (sir-module-forms (dsl-read-file c7))))
  (check-equal? (length (hash-ref c7-ports 'ports)) 7)
  (check-true (check-port-records (hash-ref c7-ports 'ports)))
  (check-true (check-locks (hash-ref c7-ports 'locks)))

  ;; ---- EM-04 / EM-05: obligations on request slots, through kir-verify ----
  (define types (hasheq 'Qty (hasheq 'int (hasheq 'bits 32 'signed #t) 'min 0 'max 1000)
                        'Ev (hasheq 'record '(("project" "Qty" "always") ("n" "Qty" "always")))))
  (define port (hasheq 'name "events" 'kind "enqueue" 'sync "async"
                       'ops (list (hasheq 'op "put" 'in "Ev" 'out "unit" 'max_per_step 1))
                       'phase '("post_commit") 'failure (hasheq 'policy "swallow") 'requires_sweeper #t 'idempotency "none"
                       'dry_run "suppress" 'scope_key '("tenant" "project") 'delivery "at_least_once"
                       'model "delayed_fifo" 'verify "forall_valuations"))
  (define (spec slot #:port [p port] #:inputs [inputs '("src" "qty" "dry" "project")])
    (define bounds (hash "src" '(0 1000) "qty" '(0 1000) "dry" '(0 1) "project" '(0 1000)))
    (hasheq 'module "g2_29_eff" 'types types
            'transitions (list (list "send" #t "xs" "keep"
                                     '(("sql-begin" "t") ("sql-commit" "t") ("emit" "events" "put" "post_commit"))
                                     (list slot)))
            'signature (hasheq 'state (list (hasheq 'name "xs" 'len 2 'min 0 'max 1000 'diag "x"))
                               'selector (hasheq 'name "op")
                               'input (for/list ([n inputs]) (hasheq 'name n 'min (car (hash-ref bounds n)) 'max (cadr (hash-ref bounds n))))
                               'output (hasheq 'tag (hasheq 'reject -1) 'fields '())
                               'effects (hasheq 'ports (list p))
                               'contracts (hasheq 'keep 0))))
  (define (verify sp) (diag (lambda () (kir-verify (elaborate-spec sp) kir-rules))))
  (define (rule-of sp) (let ([d (verify sp)]) (and d (hash-ref d 'rule))))
  (define good '("if" ("=" "dry" 1) ("none") ("some" ("record" "Ev" "project" "qty"))))
  (check-false (verify (spec good)) "the guarded, in-scope emit verifies")
  ;; EM-05: a suppress port's request under dry-run.
  (check-equal? (rule-of (spec '("some" ("record" "Ev" "project" "qty")))) "dry-run"
                "EM-05: an emit under dry = 1 on a suppress port must be rejected")
  ;; EM-04: a project-scoped request carrying another project's word.
  (check-equal? (rule-of (spec '("if" ("=" "dry" 1) ("none") ("some" ("record" "Ev" "src" "qty"))))) "scope"
                "EM-04: a project-scoped request with a cross-project word must be rejected")
  ;; The declarations the obligations need fail closed when missing.
  (check-equal? (rule-of (spec '("some" ("record" "Ev" "project" "qty")) #:inputs '("src" "qty" "project"))) "dry-run")
  (check-equal? (rule-of (spec '("if" ("=" "dry" 1) ("none") ("some" ("record" "Ev" "src" "qty"))) #:inputs '("src" "qty" "dry"))) "scope")
  ;; Without the scope or the suppression, the same payloads verify (the rules are the ports').
  (check-false (verify (spec '("some" ("record" "Ev" "src" "qty")) #:port (hash-set* port 'dry_run "execute" 'scope_key "tenant" 'phase '("in_tx" "post_commit")))))
  ;; The protocol leg sees the ports: a post_commit emit before the commit is rejected (EM-01).
  (check-equal? (rule-of (hash-set (spec good) 'transitions
                                   (list (list "send" #t "xs" "keep" '(("emit" "events" "put" "post_commit") ("sql-begin" "t") ("sql-commit" "t"))
                                               (list good)))))
                "effect-phase" "EM-01: through kir-verify")
  ;; G2S-07 (RATIFY W5; the G2-34 advisory): the emit-token <-> request-slot link through kir-verify.
  ;; A slot that can be some needs its (emit events put _) token in the row; a token whose op has no
  ;; request slot names a request no word carries. A token with its slot none (dry-run, or a
  ;; conditional request) is allowed: `good` above.
  (define (with-effects sp effs) (hash-set sp 'transitions (list (list-set (car (hash-ref sp 'transitions)) 4 effs))))
  (check-equal? (rule-of (with-effects (spec good) '(("sql-begin" "t") ("sql-commit" "t")))) "slot-link"
                "SL-1: a request slot that can be some with no emit token must be rejected")
  (check-equal? (rule-of (with-effects (spec '("none")) '(("sql-begin" "t") ("sql-commit" "t") ("emit" "events" "put" "post_commit") ("emit" "events" "put" "post_commit"))))
                #f "two tokens, no request: allowed (at most, not exactly)")
  (check-equal? (rule-of (with-effects (spec good #:port (hash-set port 'ops (list (hasheq 'op "put" 'in "Ev" 'out "unit" 'max_per_step 1) (hasheq 'op "peek" 'in "Ev" 'out "unit"))))
                                       '(("sql-begin" "t") ("sql-commit" "t") ("emit" "events" "put" "post_commit") ("emit" "events" "peek" "post_commit"))))
                "slot-link" "SL-1: an emit token on an op with no request slot must be rejected")
  (check-equal? (rule-of (spec '("if" ("=" "dry" 1) ("none") ("some" ("record" "Ev" "project" "qty"))) #:port (hash-set port 'ops (list (hasheq 'op "put" 'in "Ev" 'out "unit" 'max_per_step 2)))))
                #f "one token, two slots of which at most one is some: allowed")
  ;; A port record error is reported by kir-verify (EM-06).
  (check-equal? (rule-of (spec good #:port (hash-remove port 'sync))) "port-field" "EM-06: through kir-verify"))
