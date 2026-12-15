;; KX-full stage b-eff (G2S-03b): twins comparing the Shen leg against effect-sig and protocol-rules
;; (G2-29). tcb-report class: out (test corpus). Run by compiler/lang/g2s-kx.rkt --suite eff.
;;
;; The verdict oracle is Racket, in-process: the module (the prelude plus the case) is read by
;; dsl-read; its port forms become effect-sig records through effect-sig's own sir->ports and are
;; judged by check-port-records; then the case's token program is judged by protocol-rules'
;; check-protocol against those records. PASS = both accept; REJECT = a diagnostic from either. The
;; Shen verdict (the same module typed by the pinned Shen through g2s-decl and the kernel, G2S-R1
;; mapping) must equal it, in both directions. ERROR or UNKNOWN on either side is red.
;; The role (pass | fail) is corpus integrity: a fail twin must be rejected by Racket at its site
;; (the diagnostic's rule, and its reason matching the site's format) and by Shen in the named
;; definition; a pass twin must be accepted by Racket.
;;
;; (prelude TEXT): declarations every case is typed under. Every port is a complete effect-sig
;;   record (sync, failure, dry-run, scope-key, model, verify), so a twin is rejected only at the
;;   field under test.
;; (cases (NAME pass SITE SHEN TOKENS) | (NAME fail SITE SHEN-DEF SHEN TOKENS) ...)
;;   SHEN    the case's forms (ports it declares, then (op o ...)), appended to the prelude
;;   TOKENS  the op's effects column as protocol-rules tokens, translated by hand (stage b-op checks
;;           each against op-elab's elaboration of the same op, g2s-kx.rkt suite op): each (tx ...) is
;;           ("sql-begin" tN) ... ("sql-commit" tN), a nested tx a nested begin; (savepoint N) /
;;           (release N) is ("sql-savepoint" N) / ("sql-release" N); (emit P O A (phase PH)) is
;;           ("emit" P O PH) with - spelt _. A port read (let-port) is an input word, not a token.
;;           TOKENS is the op's normal path: protocol-rules has no dry-run token (G2-29 RECORD item
;;           7), so the dry-run leg is judged by effect-sig's declaration rule EM-10 alone.
;;           The suite checks that the emit tokens equal the S-IR's emit statements, in order.
;; (neighbours (FAIL PASS) ...): every fail twin once, with a pass twin.
;; (known (NAME SHEN-VERDICT RACKET SHEN TOKENS WHY) ...): recorded divergences, outside the twins and
;;   asserted exactly (RACKET is pass or the site id Racket rejects at), so a change either way is
;;   seen. Reported for a ruling (wf3/G2S-03b-eff/RECORD.md).
;; (dispositions (ID RULE FORMAT twin) | (ID RULE FORMAT no-schema WHY) ...): every rejection site of
;;   effect-sig.rkt ((fail RULE FMT ...), (sfail FMT ...) as rule "sir") and protocol-rules.rkt
;;   ((phase-fail FMT ...) as "effect-phase"; (needs C WHY) as "emit ~a ~a at PH: WHY", PH the
;;   literal phase of its case clause where it has one; (error 'protocol FMT ...) as
;;   "journal-discipline" with reason "protocol: FMT"). The suite extracts the sites from the
;;   sources and requires this list to equal them exactly.
((prelude "(type uid (newtype (int 32 signed (min 1))))
(table issue (db tenant) (columns (id uid not-null) (project_id uid not-null)))
(port ev-post (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit)
  (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(port ev-legacy (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit) (legacy-phase in-tx)
  (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(port rd-pre (kind control-read) (sync sync) (op check (in uid) (out boolean)) (phase pre-tx in-tx)
  (failure (default false)) (dry-run execute) (scope-key tenant) (model flag-valuation)
  (verify forall-valuations))")
 (cases
  ;; EM-LP1 (L§6): the as-is in-transaction emit only on a port declaring (legacy-phase in-tx)
  (lp1-pass pass em-lp1
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (emit ev-legacy created (record (issue-id p)) (phase legacy-in-tx)))
        (respond 201 1)))"
   (("sql-begin" "t1") ("emit" "ev_legacy" "created" "legacy_in_tx") ("sql-commit" "t1")))
  (lp1-fail fail em-lp1 g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (emit ev-post created (record (issue-id p)) (phase legacy-in-tx)))
        (respond 201 1)))"
   (("sql-begin" "t1") ("emit" "ev_post" "created" "legacy_in_tx") ("sql-commit" "t1")))
  (lp1-notx-fail fail legacy-outside-tx g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (emit ev-legacy created (record (issue-id p)) (phase legacy-in-tx)) (respond 201 1)))"
   (("emit" "ev_legacy" "created" "legacy_in_tx")))
  ;; EM-01 / EM-07: post-commit only right after the outermost commit
  (em01-pass pass post-commit
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-post created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_post" "created" "post_commit")))
  (em01-fail fail post-commit g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (emit ev-post created (record (issue-id p)) (phase post-commit)))
        (respond 201 1)))"
   (("sql-begin" "t1") ("emit" "ev_post" "created" "post_commit") ("sql-commit" "t1")))
  (em01-notx-fail fail post-commit g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (emit ev-post created (record (issue-id p)) (phase post-commit)) (respond 201 1)))"
   (("emit" "ev_post" "created" "post_commit")))
  (em01-before-fail fail post-commit g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (emit ev-post created (record (issue-id p)) (phase post-commit))
        (tx (insert ins issue (values (project_id p))))
        (respond 201 1)))"
   (("emit" "ev_post" "created" "post_commit") ("sql-begin" "t1") ("sql-commit" "t1")))
  (em07-pass pass post-commit
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (tx (let z 1)))
        (emit ev-post created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-begin" "t2") ("sql-commit" "t2") ("sql-commit" "t1") ("emit" "ev_post" "created" "post_commit")))
  (em07-fail fail post-commit g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (tx (let z 1))
            (emit ev-post created (record (issue-id p)) (phase post-commit)))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-begin" "t2") ("sql-commit" "t2") ("emit" "ev_post" "created" "post_commit") ("sql-commit" "t1")))
  ;; the emit's port, op and phase
  (phase-fail fail not-in-phase g2s.op.o
   "(port ev-handler (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-handler)
  (failure swallow) (dry-run suppress) (scope-key tenant) (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-handler created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_handler" "created" "post_commit")))
  (noport-fail fail no-port g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-nosuch created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_nosuch" "created" "post_commit")))
  (noop-fail fail no-op g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-post deleted (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_post" "deleted" "post_commit")))
  (worker-fail fail worker g2s.op.o
   "(port ev-bg (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase worker)
  (failure swallow) (dry-run suppress) (scope-key tenant) (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-bg created (record (issue-id p)) (phase worker))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_bg" "created" "worker")))
  (badphase-fail fail unknown-phase g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-post created (record (issue-id p)) (phase after-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_post" "created" "after_commit")))
  ;; savepoints only inside a transaction
  (sp-pass pass savepoint-outside-tx
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (savepoint s) (release s)) (respond 201 1)))"
   (("sql-begin" "t1") ("sql-savepoint" "s") ("sql-release" "s") ("sql-commit" "t1")))
  (sp-notx-fail fail savepoint-outside-tx g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (savepoint s) (tx (insert ins issue (values (project_id p)))) (respond 201 1)))"
   (("sql-savepoint" "s") ("sql-begin" "t1") ("sql-commit" "t1")))
  ;; port records (effect-sig) where Shen has the matching rule: the port is used, so Shen's
  ;; use-site rejection meets effect-sig's declaration rejection
  (em08-pass pass delivery
   "(port ev-del (kind enqueue) (sync async) (delivery best-effort)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit)
  (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-del created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_del" "created" "post_commit")))
  (em08-fail fail delivery g2s.op.o
   "(port ev-del (kind enqueue) (sync async)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit)
  (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-del created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_del" "created" "post_commit")))
  (kind-missing-fail fail missing-field g2s.op.o
   "(port ev-del (sync async) (delivery best-effort)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit)
  (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-del created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_del" "created" "post_commit")))
  (kind-bad-fail fail bad-field g2s.op.o
   "(port ev-del (kind publish) (sync async) (delivery best-effort)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit)
  (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-del created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_del" "created" "post_commit")))
  (rd-pre-pass pass guard-phase
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port ok rd-pre check p) (unless ok (respond 403 0)) (respond 201 1)))"
   ())
  (em03-fail fail em03 g2s.op.o
   "(port ev-pre (kind enqueue) (sync async) (delivery at-least-once) (op check (in uid) (out boolean))
  (phase pre-tx) (failure swallow) (dry-run suppress) (scope-key tenant) (model scripted-fanout)
  (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port ok ev-pre check p) (unless ok (respond 403 0)) (respond 201 1)))"
   ())
  (em09-fail fail em09 g2s.op.o
   "(port dec (kind consume-decide) (sync sync) (delivery at-most-once) (op check (in uid) (out boolean))
  (phase pre-tx) (failure (fail-open true)) (idempotency none) (dry-run execute) (scope-key tenant)
  (model token-bucket) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port ok dec check p) (unless ok (respond 403 0)) (respond 201 1)))"
   ())
  (guard-post-fail fail guard-phase g2s.op.o
   "(port rd-post (kind control-read) (sync sync) (op check (in uid) (out boolean)) (phase post-commit)
  (failure (default false)) (dry-run execute) (scope-key tenant) (model flag-valuation)
  (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port ok rd-post check p) (unless ok (respond 403 0)) (respond 201 1)))"
   ())
  ;; EM-10: a dry-run op's post-commit emit; Shen judges it in the dry-run leg g2s.dry.o, effect-sig
  ;; at the port (dry-run execute with a post-commit-only phase set)
  (em10-pass pass em10
   "(op o (route post \"/x\") (pipeline (dry-run (header \"X\") (outer-tx))) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-post created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_post" "created" "post_commit")))
  (em10-fail fail em10 g2s.dry.o
   "(port ev-exec (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit)
  (failure (propagate 500)) (dry-run execute) (scope-key tenant) (model scripted-fanout)
  (verify forall-valuations))
(op o (route post \"/x\") (pipeline (dry-run (header \"X\") (outer-tx))) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-exec created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_exec" "created" "post_commit"))))
 (neighbours
  (lp1-fail lp1-pass) (lp1-notx-fail lp1-pass)
  (em01-fail em01-pass) (em01-notx-fail em01-pass) (em01-before-fail em01-pass) (em07-fail em07-pass)
  (phase-fail em01-pass) (noport-fail em01-pass) (noop-fail em01-pass) (worker-fail em01-pass)
  (badphase-fail em01-pass) (sp-notx-fail sp-pass)
  (em08-fail em08-pass) (kind-missing-fail em08-pass) (kind-bad-fail em08-pass)
  (em03-fail rd-pre-pass) (em09-fail rd-pre-pass) (guard-post-fail rd-pre-pass)
  (em10-fail em10-pass))
 (known
  ;; Recheck N7: only post-commit and legacy-in-tx have an emit statement form in the DSL (K9); a
  ;; pre-tx / in-tx / post-handler emit has no Shen rule. Adding forms is a language ruling
  (k-emit-pre-tx reject pass
   "(port ev-pre (kind enqueue) (sync async) (delivery at-least-once) (op created (in (record (issue-id uid))) (out unit))
  (phase pre-tx) (failure swallow) (dry-run suppress) (scope-key tenant) (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (emit ev-pre created (record (issue-id p)) (phase pre-tx)) (tx (insert ins issue (values (project_id p)))) (respond 201 1)))"
   (("emit" "ev_pre" "created" "pre_tx") ("sql-begin" "t1") ("sql-commit" "t1"))
   "N7: no pre-tx emit form; protocol-rules admits it before any sql-begin")
  (k-emit-in-tx reject pass
   "(port ev-in (kind enqueue) (sync async) (delivery at-least-once) (op created (in (record (issue-id uid))) (out unit))
  (phase in-tx) (failure swallow) (dry-run suppress) (scope-key tenant) (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (emit ev-in created (record (issue-id p)) (phase in-tx))) (respond 201 1)))"
   (("sql-begin" "t1") ("emit" "ev_in" "created" "in_tx") ("sql-commit" "t1"))
   "N7: no in-tx emit form (only legacy-in-tx); protocol-rules admits it inside a transaction on a port whose phase has in_tx")
  (k-emit-post-handler reject pass
   "(port ev-handler (kind enqueue) (sync async) (delivery at-least-once) (op created (in (record (issue-id uid))) (out unit))
  (phase post-handler) (failure swallow) (dry-run suppress) (scope-key tenant) (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p)))) (emit ev-handler created (record (issue-id p)) (phase post-handler)) (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_handler" "created" "post_handler"))
   "N7: no post-handler (nor in-handler) emit form; protocol-rules admits it outside every transaction")
  ;; savepoint names: the Shen stmt index does not track them
  (k-release-unknown pass no-savepoint
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))) (release s)) (respond 201 1)))"
   (("sql-begin" "t1") ("sql-release" "s") ("sql-commit" "t1"))
   "Shen types (release N) at any (in D); protocol-rules needs a live savepoint N at the current level")
  ;; declaration vs use: effect-sig judges every declared port record; Shen gives a port's facts
  ;; (or none) and judges only its uses, and has no rule for the Racket-only fields (EM-06 sync)
  (k-sync-missing pass missing-field
   "(port ev-nosync (kind enqueue) (delivery at-least-once) (op created (in (record (issue-id uid))) (out unit))
  (phase post-commit) (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p)))) (emit ev-nosync created (record (issue-id p)) (phase post-commit)) (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_nosync" "created" "post_commit"))
   "EM-06: sync is effect-sig's (Racket-only, labels.rktd); the Shen kernel has no rule for it")
  (k-em03-unused pass em03
   "(port ev-pre (kind enqueue) (sync async) (delivery at-least-once) (op check (in uid) (out boolean))
  (phase pre-tx) (failure swallow) (dry-run suppress) (scope-key tenant) (model scripted-fanout)
  (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path))) (body (respond 201 1)))"
   ()
   "EM-03 at declaration: effect-sig rejects the record; Shen rejects only a let-port of it (em03-fail)")
  ;; dry-run: Shen's dry-run leg is stricter than the declaration rule EM-10
  (k-dry-execute reject pass
   "(port ev-exec (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase in-tx post-commit)
  (failure (propagate 500)) (dry-run execute) (scope-key tenant) (model scripted-fanout)
  (verify forall-valuations))
(op o (route post \"/x\") (pipeline (dry-run (header \"X\") (outer-tx))) (input (p uid (in path)))
  (body (tx (insert ins issue (values (project_id p))))
        (emit ev-exec created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))"
   (("sql-begin" "t1") ("sql-commit" "t1") ("emit" "ev_exec" "created" "post_commit"))
   "Shen's g2s.dry leg needs (dry-run suppress) for every post-commit emit; effect-sig rejects execute only with a post_commit-only phase set (EM-10), and protocol-rules has no dry-run token"))
 (dispositions
  ;; effect-sig.rkt: the port record (check-port, check-failure, check-port-records)
  (failure-keys "port-field" "~a.failure ~s: bad keys" no-schema "failure policy: Racket-only (effect-sig); the Shen kernel reads no failure field (g2s-decl port-instances)")
  (failure-status "port-field" "~a.failure: propagate needs an HTTP status" no-schema "failure policy: Racket-only")
  (failure-value "port-failure" "~a.failure: ~a value ~s does not have type ~s (EM-02)" no-schema "EM-02, failure value typing: Racket-only (labels.rktd has no EM-02 id)")
  (failure-degrade "port-field" "~a.failure: degrade_to needs a source" no-schema "failure policy: Racket-only")
  (failure-retry "port-field" "~a.failure: bad retry" no-schema "failure policy: Racket-only")
  (failure-policy "port-field" "~a.failure: unknown policy ~s" no-schema "failure policy: Racket-only")
  (port-name "port-field" "a port needs an identifier name: ~s" no-schema "a DSL port name is a symbol; sir->ports spells it with _ (the S-IR reader fixes the shape)")
  (missing-field "port-field" "~a: missing field ~a (EM-06 for sync)" twin)
  (bad-field "port-field" "~a: bad ~a ~s ~a" twin)
  (delivery "port-delivery" "~a: kind ~a needs delivery (EM-08)" twin)
  (ops-shape "port-field" "~a: ops must be unique {op, in, out, max_per_step?, codec?} records" no-schema "op record shape: Racket-only; g2s-decl gives one pcall fact per op form")
  (max-per-step "port-field" "~a: max_per_step must be in 1..64" no-schema "max-per-step: Racket-only (request slots, G2-16); the Shen kernel reads none")
  (em09 "port-kind" "~a: consume_decide op ~a used as an input word; it is a Port Req/Resp (EM-09)" twin)
  (em03 "port-kind" "~a: ~a op ~a read as an input word with a result (EM-03)" twin)
  (phase-set "port-field" "~a: phase must be a non-empty set of ~a" no-schema "phase set shape: Racket-only; g2s-decl gives a fact per known phase")
  (guard-phase "port-kind" "~a: a ~a result feeds guards and cannot be at ~a" twin)
  (legacy-phase "port-field" "~a: legacy_phase ~s must be one phase outside phase ~a" no-schema "legacy-phase validity: Racket-only; g2s-decl reads (legacy-phase in-tx) only")
  (sweeper "port-sweeper" "~a: an enqueue with swallow at post_commit needs requires_sweeper true" no-schema "requires-sweeper: Racket-only (L§6)")
  (dry-simulate "port-dry-run" "~a: dry_run simulate is not admitted until defined (A4)" no-schema "dry-run simulate: Racket-only; g2s-decl reads (dry-run suppress) only")
  (em10 "port-dry-run" "~a: dry_run execute with a post_commit-only phase (EM-10)" twin)
  (ports-list "port-field" "effects.ports must be a list" no-schema "unreachable from DSL: sir->ports always gives a list")
  (port-dup "port-field" "duplicate port name" no-schema "port name uniqueness: Racket-only (kir-sig/effect-sig); g2s-decl emits one datatype per port form")
  ;; effect-sig.rkt: the signature (check-ports!) and the locks (check-locks): not on this twin path
  (sig-dry "dry-run" "port ~a suppresses dry-run requests: the signature needs the input word dry (0..1)" no-schema "check-ports!: needs the K-IR signature's request slots; op-elab (G2-34) builds the op machine, not K-IR rows, and does not call check-ports!. RATIFY W5 makes these twins once ops lower to K-IR rows (G4): G2S-07 lowers no op to rows (its L3 loop runs the S-IR; the machine has no bindings); the slot link half is effect-sig's slot-link, SL-1")
  (sig-scope "scope" "port ~a is project-scoped: the signature needs the context input project" no-schema "check-ports!: needs the K-IR signature; op-elab (G2-34) does not call it. RATIFY W5 makes it a twin once ops lower to K-IR rows (G4); G2S-07 lowers no op to rows")
  (sig-scope-slot "scope" "port ~a is project-scoped: slot ~a has no one-word project field" no-schema "check-ports!: needs the K-IR signature's request slots; op-elab (G2-34) does not call it. RATIFY W5 makes it a twin once ops lower to K-IR rows (G4); G2S-07 lowers no op to rows")
  ;; G2S-07 (RATIFY W5): the emit-token <-> request-slot link on K-IR rows (effect-obligations, run by
  ;; kir-verify per row; the obligation half has no site here). Killed through kir-verify by SL-1.
  (slot-link-noslot "slot-link" "emit ~a ~a: the op has no request slot (max_per_step), so no K-IR word carries the request" no-schema "effect-obligations on K-IR rows (kir-verify): the Shen kernel types DSL ops, not K-IR rows; op-elab's slot-link is its op-machine twin (suite op)")
  (locks-list "lock" "locks must be a list" no-schema "check-locks: lock records; the Shen kernel has lock-name facts only")
  (lock-record "lock" "lock ~s: bad record" no-schema "check-locks: lock records; the Shen kernel has lock-name facts only")
  (lock-scope "lock" "lock ~a: scope must be server; GET_LOCK crosses tenant databases (C2)" no-schema "check-locks: lock records; the Shen kernel has lock-name facts only")
  (lock-participant "lock" "lock ~a: bad participant ~s" no-schema "check-locks: lock records; the Shen kernel has lock-name facts only")
  ;; effect-sig.rkt: sir->ports, the S-IR -> record conversion (malformed declaration forms)
  (sir-value "sir" "unsupported value ~s" no-schema "S-IR conversion of a declaration form: its shape is the S-IR reader's and lint's (G2S-02), not Shen typing")
  (sir-type "sir" "unsupported type ~s" no-schema "S-IR conversion of a declaration form")
  (sir-clause "sir" "~a: bad clause ~s" no-schema "S-IR conversion of a declaration form")
  (sir-dup "sir" "~a: duplicate ~a" no-schema "S-IR conversion of a declaration form")
  (sir-op-clause "sir" "op ~a: unknown clause ~a" no-schema "S-IR conversion of a declaration form")
  (sir-op "sir" "bad op ~s" no-schema "S-IR conversion of a declaration form")
  (sir-failure "sir" "unsupported failure ~s" no-schema "S-IR conversion of a declaration form")
  (sir-idempotency "sir" "bad idempotency ~s" no-schema "S-IR conversion of a declaration form")
  (sir-scope-key "sir" "bad scope-key ~s" no-schema "S-IR conversion of a declaration form")
  (sir-memo "sir" "bad ~a ~s" no-schema "S-IR conversion of a declaration form")
  (sir-verify "sir" "bad verify ~s" no-schema "S-IR conversion of a declaration form")
  (sir-crash "sir" "bad crash point ~s" no-schema "S-IR conversion of a declaration form")
  (sir-port-field "sir" "port ~a: unknown field ~a" no-schema "S-IR conversion of a declaration form (g2s-decl ignores unknown port fields)")
  (sir-template "sir" "bad template" no-schema "lock-decl conversion: not on this twin path (port forms only)")
  (sir-site "sir" "bad site" no-schema "lock-decl conversion: not on this twin path")
  (sir-participant "sir" "bad participant ~s" no-schema "lock-decl conversion: not on this twin path")
  (sir-lock-field "sir" "lock-decl ~a: unknown field ~a" no-schema "lock-decl conversion: not on this twin path")
  ;; protocol-rules.rkt: transaction structure
  (journal-token "journal-discipline" "protocol: token ~a in ~a; requires ~a" no-schema "G1 journal tokens: no DSL form")
  (not-innermost "journal-discipline" "protocol: ~a ~a: not the innermost open transaction (open: ~a)" no-schema "unreachable from DSL: (tx ...) is block-structured")
  (already-open "journal-discipline" "protocol: sql-begin ~a: already open" no-schema "unreachable from DSL: (tx ...) is block-structured")
  (savepoint-outside-tx "journal-discipline" "protocol: ~a ~a outside a transaction" twin)
  (savepoint-live "journal-discipline" "protocol: sql-savepoint ~a: already live" no-schema "savepoint names: not tracked by the Shen stmt index (known k-release-unknown)")
  (no-savepoint "journal-discipline" "protocol: ~a ~a: no such savepoint at this level" no-schema "savepoint names: not tracked by the Shen stmt index (known k-release-unknown)")
  (malformed-token "journal-discipline" "protocol: malformed effect token ~s" no-schema "token encoding: corpus integrity, no DSL form")
  (unclosed "journal-discipline" "protocol: unclosed transactions" no-schema "unreachable from DSL: (tx ...) is block-structured")
  ;; protocol-rules.rkt: emit against the ports
  (no-port "effect-phase" "emit ~a: no such port" twin)
  (no-op "effect-phase" "emit ~a ~a: no such op" twin)
  (legacy-outside-tx "effect-phase" "emit ~a ~a at legacy_in_tx: outside a transaction" twin)
  (em-lp1 "effect-phase" "emit ~a ~a at legacy_in_tx: the port declares no legacy_phase in_tx (EM-LP1)" twin)
  (not-in-phase "effect-phase" "emit ~a ~a at ~a: not in the port's phase ~a" twin)
  (pre-tx-after-begin "effect-phase" "emit ~a ~a at pre_tx: after a sql-begin" no-schema "N7: no pre-tx emit form in the DSL (known k-emit-pre-tx)")
  (in-tx-outside "effect-phase" "emit ~a ~a at in_tx: outside a transaction" no-schema "N7: no in-tx emit form in the DSL (known k-emit-in-tx)")
  (post-commit "effect-phase" "emit ~a ~a at post_commit: not after an outermost commit (EM-01, EM-07)" twin)
  (post-handler-inside "effect-phase" "emit ~a ~a at post_handler: inside a transaction" no-schema "N7: no post-handler emit form in the DSL (known k-emit-post-handler)")
  (worker "effect-phase" "emit ~a ~a: worker effects never appear in a request program" twin)
  (unknown-phase "effect-phase" "emit ~a ~a: unknown phase ~s" twin)))
