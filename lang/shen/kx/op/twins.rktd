;; KX-full stage b-op (G2S-03b): twins comparing the Shen leg against op-elab (G2-34).
;; tcb-report class: out (test corpus). Run by compiler/lang/g2s-kx.rkt --suite op.
;;
;; The verdict oracle is op-elab, in-process: the module (the prelude plus the case) is read by
;; dsl-read and every op of it goes through op-elab's op-check-forms (collect-decls with effect-sig's
;; check-port-records, the op machine, every flag valuation and dry value, check-protocol on every
;; path's token program). PASS = op-elab accepts; REJECT = an op-elab (or effect-sig/protocol-rules,
;; through it) diagnostic. The Shen verdict (the same module typed by the pinned Shen through g2s-decl
;; and the kernel, G2S-R1 mapping) must equal it, in both directions. ERROR or UNKNOWN on either side
;; is red. This replaces the hand-translated token programs of suite eff for the op as a whole: here
;; the elaborator builds every path.
;; The role (pass | fail) is corpus integrity: a fail twin must be rejected by op-elab at its site
;; (the diagnostic's rule, and its reason matching the site's format) and by Shen in the named
;; definition (g2s.op.O, or g2s.dry.O for the dry-run leg); a pass twin must be accepted by op-elab.
;; Every op of a twin is named o, so the Shen definition name does not tell two reasons apart: each
;; fail twin therefore has a pass neighbour that differs from it only in the construct under test.
;;
;; (prelude TEXT): declarations every case is typed under. Every port is a complete effect-sig record,
;;   every error and lock is declared and the sql-errors map covers every class the prelude's tables
;;   can raise, so a fail twin is rejected only at the construct under test.
;; (cases (NAME pass SITE SHEN) | (NAME fail SITE SHEN-DEF SHEN INNER ...) ...)
;;   SHEN   the case's forms (ports it declares, then (op o ...)), appended to the prelude
;;   INNER  for the wrapper sites (err-cooccur "~a: ~a" wraps q-rules' err-cooccur, phase "~a: ~a on
;;          ~s" wraps protocol-rules' check-protocol): substrings the reason must also contain, naming
;;          the inner rule
;; (neighbours (FAIL PASS) ...): every fail twin once, with its minimal-edit pass twin.
;; (known (NAME SHEN-VERDICT RACKET SHEN WHY) ...): recorded divergences, outside the twins and
;;   asserted exactly (RACKET is pass or the site id op-elab rejects at), so a change either way is
;;   seen. Reported for a ruling (wf3/G2S-03b-op/RECORD.md).
;; (dispositions (ID RULE FORMAT twin) | (ID RULE FORMAT no-schema WHY) ...): every rejection site of
;;   op-elab.rkt: (reject RULE FMT ...), and for each (stop WHY ...) node the site ("respond" "~a: WHY
;;   (dry=~a)") of the reject that reaches it. A (RULE FMT) pair written more than once in op-elab.rkt
;;   (scope "unbound name", error-case "fail names undeclared error", dml "no such table") is one site.
;;   The suite extracts the sites from the source and requires this list to equal them exactly.
((prelude "(type uid (newtype (int 32 signed (min 1))))
(type t10 (text (len 10 char) utf8mb4 utf8mb4_bin))
(table issue (db tenant) (columns (id uid not-null) (project_id uid not-null) (name t10 null))
  (refine (name (option t10))))
(query q-get (db tenant) (params (p uid))
  (body (select (where (from issue i) (= i.id p)) (c i.project_id)))
  (result (record (c uid always))) (cardinality one))
(http-error bad (status 400))
(http-error busy (status 422))
(http-error rejected (status 400))
(http-error conflict (status 409))
(sql-errors rejected (too-long not-null out-of-range dup-key fk-missing))
(env-outcome deadlock (post-state tx-rolled-back) (map conflict))
(lock-decl lk (template \"k:~a\" uid) (timeout-s 30) (scope server) (lifetime outermost-tx) (reentrant counted) (sqlite unsupported))
(port ev-post (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit)
  (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(port ev-legacy (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase post-commit) (legacy-phase in-tx)
  (failure swallow) (requires-sweeper true) (dry-run suppress) (scope-key tenant)
  (model scripted-fanout) (verify forall-valuations))
(port ev-exec (kind enqueue) (sync async) (delivery at-least-once)
  (op created (in (record (issue-id uid))) (out unit)) (phase in-tx post-commit)
  (failure (propagate 500)) (dry-run execute) (scope-key tenant) (model scripted-fanout)
  (verify forall-valuations))
(port aud (kind append) (sync sync) (op put (in uid) (out unit)) (phase pre-tx)
  (failure swallow) (idempotency none) (dry-run execute) (scope-key tenant) (delivery best-effort)
  (model append-log) (verify forall-valuations))
(port flags (kind control-read) (sync sync) (op enabled (in uid) (out boolean)) (phase pre-tx in-tx)
  (failure (default false)) (dry-run execute) (scope-key tenant) (model flag-valuation)
  (verify forall-valuations))
(port clock (kind control-read) (sync sync) (op now (in uid) (out boolean)) (phase pre-tx)
  (failure (default false)) (dry-run execute) (scope-key tenant) (model flag-valuation)
  (verify forall-valuations))")
 (cases
  ;; the whole shape: a flag-gated lock, a read, an insert with its on-arm, the outermost commit and
  ;; a post-commit emit (every flag valuation; the deadlock edge)
  (op-pass pass phase-wrap
   "(op o (route post \"/x\") (pipeline (authenticate public-api (on-fail bad))) (input (p uid (in path)))
  (body (let-port f flags enabled p)
        (tx (on-env deadlock)
          (when f (lock got lk p) (unless (some-is got 1) (fail busy)))
          (read-one r q-get (p))
          (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (fail rejected (cause s)))))
        (emit ev-post created (record (issue-id p)) (phase post-commit))
        (respond 201 1)))")
  ;; port calls: the port, its op, its phase, its kind (DSL-KERNEL K9 op-level checks)
  (letport-pass pass no-port
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port x flags enabled p) (when x (fail bad)) (respond 201 1)))")
  (noport-fail fail no-port g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port x nope enabled p) (when x (fail bad)) (respond 201 1)))")
  (noop-fail fail no-op g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port x flags nope p) (when x (fail bad)) (respond 201 1)))")
  (letport-tx-pass pass let-port-phase
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (let-port n flags enabled p) (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))")
  (letport-phase-fail fail let-port-phase g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (let-port n clock now p) (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))")
  (letport-plain-pass pass em03
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port x flags enabled p) (respond 201 1)))")
  (em03-fail fail em03 g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port x aud put p) (respond 201 1)))")
  (emit-pass pass emit-kind
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)))) (emit ev-post created (record (issue-id p)) (phase post-commit)) (respond 201 1)))")
  (emit-kind-fail fail emit-kind g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)))) (emit flags enabled p (phase post-commit)) (respond 201 1)))")
  ;; errors and names
  (undecl-error-fail fail fail-undeclared g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port x flags enabled p) (when x (fail nope)) (respond 201 1)))")
  (respond-pass pass unbound
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (respond 201 p)))")
  (unbound-fail fail unbound g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (respond 201 q)))")
  ;; queries
  (read-pass pass no-query
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (read-one r q-get (p))) (respond 201 1)))")
  (noquery-fail fail no-query g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (read-one r q-nope (p))) (respond 201 1)))")
  (qarity-fail fail query-arity g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (read-one r q-get (p p))) (respond 201 1)))")
  ;; DML (K8, A6, A7)
  (insert-pass pass no-table
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))")
  (notable-fail fail no-table g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins nope (values (id p) (project_id p)))) (respond 201 1)))")
  (nocol-fail fail no-column g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (zz p)))) (respond 201 1)))")
  (dmlout-fail fail dml-outside-tx g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (insert ins issue (values (id p) (project_id p))) (respond 201 1)))")
  (update-pass pass bad-clause
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (update-present u issue (where (= (col id) (arg p))) (assign (name (some \"a\"))))) (respond 201 1)))")
  (badclause-fail fail bad-clause g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (update-present u issue (where (= (col id) (arg p))) (frob (name (some \"a\"))))) (respond 201 1)))")
  (onarm-pass pass bad-on
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (fail rejected (cause s))))) (respond 201 1)))")
  (badon-fail fail bad-on g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)) (on (foo s) (fail rejected (cause s))))) (respond 201 1)))")
  ;; A6: an on-arm that continues starts with rollback-to
  (a6-pass pass a6-continue
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (rollback-to sp) (let z p)))) (respond 201 1)))")
  (a6-fail fail a6-continue g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)) (on (sql-err s)))) (respond 201 1)))")
  ;; the G2S-07 phase-index twin (DSL-KERNEL K8 statement typing): at (err D), after an SQL error and
  ;; before rollback-to, only fail, abort or rollback-to; a DML statement there is rejected by both
  (errphase-pass pass err-phase
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (rollback-to sp) (insert i2 issue (values (id p) (project_id p))) (fail rejected (cause s))))) (respond 201 1)))")
  (errphase-dml-fail fail err-phase g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (insert i2 issue (values (id p) (project_id p))) (fail rejected (cause s))))) (respond 201 1)))")
  (errphase-let-fail fail err-phase g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (let z p) (fail rejected (cause s))))) (respond 201 1)))")
  ;; QM-19 through op-elab: the on-arm is one handler; the sql-err binder is not inspected (Shen: the
  ;; binder has type sql-err, which no predicate takes)
  (cooc-pass pass binder-read
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port f flags enabled p) (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (rollback-to sp) (when f (fail bad)) (fail rejected (cause s))))) (respond 201 1)))")
  (cooc-fail fail binder-read g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port f flags enabled p) (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (rollback-to sp) (when (has s (enum too-long)) (fail bad)) (fail rejected (cause s))))) (respond 201 1)))")
  ;; savepoints and locks: only inside a transaction (A2, A4)
  (sp-pass pass sp-outside-tx
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))")
  (sp-out-fail fail sp-outside-tx g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (savepoint sp) (tx (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))")
  (lock-pass pass no-lock
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (lock got lk p) (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))")
  (nolock-fail fail no-lock g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (lock got nope p) (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))")
  (lockout-fail fail lock-outside-tx g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (lock got lk p) (tx (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))")
  ;; swallow (A6 + E5)
  (swallow-pass pass swallow-catches
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (swallow (as t1) (catches sql) (insert ins issue (values (id p) (project_id p))))) (respond 201 1)))")
  (swallow-fail fail swallow-catches g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (swallow (as t1) (catches everything) (insert ins issue (values (id p) (project_id p))))) (respond 201 1)))")
  ;; responses: every path reaches exactly one respond/fail (K9)
  (let-pass pass no-response
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let x p) (respond 201 x)))")
  (noresp-fail fail no-response g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let x p)))")
  (or-pass pass or-falls-through
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (read-one r q-get (p) (or (fail bad)))) (respond 201 1)))")
  (or-fail fail or-falls-through g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (read-one r q-get (p) (or (let z p)))) (respond 201 1)))")
  (case-fail fail not-elaborated g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (case p (x (respond 201 1)))))")
  ;; the phase judgment through check-protocol on every path (EM-01, EM-07, EM-LP1)
  (phase-intx-fail fail phase-wrap g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p))) (emit ev-post created (record (issue-id p)) (phase post-commit))) (respond 201 1)))"
   "not after an outermost commit")
  (legacy-pass pass phase-wrap
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p))) (emit ev-legacy created (record (issue-id p)) (phase legacy-in-tx))) (respond 201 1)))")
  (legacy-out-fail fail phase-wrap g2s.op.o
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (emit ev-legacy created (record (issue-id p)) (phase legacy-in-tx)) (tx (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))"
   "outside a transaction")
  ;; dry-run with (outer-tx): the op tx is a savepoint in `dry`, so no commit is outermost; only a
  ;; suppressed port's post-commit emit is legal (G2-DESIGN §5.2 item 5; Shen's g2s.dry leg)
  (dry-pass pass phase-wrap
   "(op o (route post \"/x\") (pipeline (dry-run (header \"X\") (outer-tx))) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)))) (emit ev-post created (record (issue-id p)) (phase post-commit)) (respond 201 1)))")
  (dry-exec-fail fail phase-wrap g2s.dry.o
   "(op o (route post \"/x\") (pipeline (dry-run (header \"X\") (outer-tx))) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)))) (emit ev-exec created (record (issue-id p)) (phase post-commit)) (respond 201 1)))"
   "not after an outermost commit")
  ;; dry-run with no (outer-tx) (RATIFY W5, k-dry-no-outer option (a)): Shen types the dry leg too;
  ;; op-elab rewrites the op's commit to rollback on dry = 1 (OE-DRY1), so only a suppressed port's
  ;; post-commit emit is legal there
  (dry-noouter-pass pass phase-wrap
   "(op o (route post \"/x\") (pipeline (dry-run (header \"X\"))) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)))) (emit ev-post created (record (issue-id p)) (phase post-commit)) (respond 201 1)))")
  (dry-noouter-fail fail phase-wrap g2s.dry.o
   "(op o (route post \"/x\") (pipeline (dry-run (header \"X\"))) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)))) (emit ev-exec created (record (issue-id p)) (phase post-commit)) (respond 201 1)))"
   "not after an outermost commit"))
 (neighbours
  (noport-fail letport-pass) (noop-fail letport-pass) (letport-phase-fail letport-tx-pass)
  (em03-fail letport-plain-pass) (emit-kind-fail emit-pass) (undecl-error-fail letport-pass)
  (unbound-fail respond-pass) (noquery-fail read-pass) (qarity-fail read-pass)
  (notable-fail insert-pass) (nocol-fail insert-pass) (dmlout-fail insert-pass)
  (badclause-fail update-pass) (badon-fail onarm-pass) (a6-fail a6-pass) (cooc-fail cooc-pass)
  (errphase-dml-fail errphase-pass) (errphase-let-fail errphase-pass)
  (sp-out-fail sp-pass) (nolock-fail lock-pass) (lockout-fail lock-pass) (swallow-fail swallow-pass)
  (noresp-fail let-pass) (or-fail or-pass) (case-fail respond-pass)
  (phase-intx-fail emit-pass) (legacy-out-fail legacy-pass) (dry-exec-fail dry-pass)
  (dry-noouter-fail dry-noouter-pass))
 (known
  ;; the on-arm binder is cause-only in op-elab (G2-34 review round 1); Shen types no fail argument
  ;; and binds the binder as a value, so these reads of it type
  (k-binder-fail-arg pass binder-fail-arg
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (fail rejected s)))) (respond 201 1)))"
   "Shen types no fail argument; op-elab admits the binder only as (cause s) (QM-19, K8 one handler)")
  (k-binder-let pass binder-read
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (savepoint sp) (insert ins issue (values (id p) (project_id p)) (on (sql-err s) (rollback-to sp) (let z s) (fail rejected (cause s))))) (respond 201 1)))"
   "Shen binds z : sql-err after rollback-to; op-elab rejects any read of the binder outside (cause s)")
  ;; EM-03 / EM-09 at the use site (G2-34 RECORD reading 2)
  (k-http-out-let-port pass em03
   "(port hook (kind http-out) (sync sync) (op call (in uid) (out unit)) (phase pre-tx) (failure swallow)
  (idempotency none) (dry-run suppress) (scope-key tenant) (delivery best-effort) (model scripted-fanout)
  (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port a hook call p) (respond 201 1)))"
   "g2s-decl gives an http-out port port-input (terms.shen's header lists only append/enqueue); op-elab rejects any let-port on a request kind")
  (k-consume-let-port reject pass
   "(port dec (kind consume-decide) (sync sync) (delivery at-least-once) (op decide (in uid) (out boolean) (max-per-step 1))
  (phase pre-tx) (failure (propagate 500)) (dry-run execute) (scope-key tenant) (model scripted-fanout)
  (verify forall-valuations))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (let-port a dec decide p) (respond 201 1)))"
   "DSL-KERNEL K9: for consume-decide a let-port is an ordered Port request (A3), as op-elab elaborates it; g2s-decl gives no port-input (EM-09 input-word reading)")
  ;; respond inside an open op transaction (G2-34 RECORD reading 5)
  (k-respond-in-tx pass respond-in-tx
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins issue (values (id p) (project_id p))) (respond 201 1))))"
   "Shen's respond needs I : open, which (in D) is; op-elab rejects a respond inside an op transaction (the commit would never run)")
  ;; op-level checks DSL-KERNEL K9 lists as Racket-only
  (k-on-env-unknown pass on-env-unknown
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (on-env nope) (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))"
   "the Shen tx rule does not read its on-env names")
  (k-pipeline-undeclared pass fail-undeclared
   "(op o (route post \"/x\") (pipeline (authenticate public-api (on-fail nope))) (input (p uid (in path)))
  (body (respond 201 1)))"
   "Shen does not type the pipeline; op-elab requires each step's error declared")
  (k-unmapped-class pass err-cooccur-map
   "(type t20 (text (len 20 char) utf8mb3 utf8mb3_general_ci))
(table tag (db tenant) (columns (id uid not-null) (note t20 null)) (refine (note (option t20))))
(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (insert ins tag (values (id p) (note (some \"a\"))))) (respond 201 1)))"
   "err-cooccur (QM-19): bad-string is reachable on a utf8mb3 column and the sql-errors map leaves it unmapped; the Shen kernel has no class map")
  (k-snapshot pass lock-after-read-view
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (tx (read-one r q-get (p)) (lock got lk p) (insert ins issue (values (id p) (project_id p)))) (respond 201 1)))"
   "QM-48 / C4: DSL-KERNEL K13 lists lock-before-read-view as op-elab's (Different); the Shen kernel has no read-view token")
  (k-collect-one-error pass collect-one-error
   "(op o (route post \"/x\") (pipeline) (input (p uid (in path)))
  (body (collect-errors v (check a (when true (fail bad))) (check b (when true (fail rejected)))) (respond 201 1)))"
   "collect-errors is PROPOSED (OPEN 6, drafts only); the Shen rule does not compare the checks' errors"))
 (dispositions
  ;; declarations (collect-decls): Racket-only, no Shen rule reads them
  (http-error-status "error-case" "http-error ~a: no (status N)" no-schema "g2s-decl gives E : http-err from the name; the status is op-elab's")
  (sql-map-twice "error-case" "sql-errors: class ~a mapped twice" no-schema "the sql-errors map is op-elab's (err-cooccur, DSL-KERNEL K9 op-level checks); Shen skips the form")
  (table-columns "dml" "table ~a: bad columns ~s" no-schema "unreachable from DSL past dsl-read and g2s-decl, which both read the column triples")
  (snapshot-branch "sql-snapshot" "legacy-snapshot ~a: unsupported branch ~a (dry-run only)" no-schema "legacy-snapshot is Racket-only (DSL-KERNEL K9 table)")
  (sql-map-undeclared "error-case" "sql-errors maps ~a to undeclared error ~a" no-schema "the sql-errors map is op-elab's; Shen skips the form")
  (env-map-undeclared "error-case" "env-outcome ~a maps to no declared error" no-schema "env-outcome maps are op-elab's; Shen skips the form")
  ;; port calls
  (no-port "port-call" "no such port ~a" twin)
  (no-op "port-call" "port ~a has no op ~a" twin)
  (let-port-phase "port-call" "~a: let-port ~a reads port ~a at ~a; it declares ~a" twin)
  (em03 "EM-03" "~a: let-port ~a on ~a port ~a: a let-port on a request-kind port is not allowed (its result could feed a guard or the response, kind rule 7); requests are emit statements" twin)
  (emit-kind "port-call" "~a: emit on port ~a of kind ~a (a request kind: append, enqueue, http_out)" twin)
  ;; errors, names
  (fail-undeclared "error-case" "~a: fail names undeclared error ~a" twin)
  (unbound "scope" "~a: unbound name ~a" twin)
  (binder-read "err-cooccur" "~a: the (on (sql-err ~a)) binder is read outside a (cause ~a) fail argument: the arm may not distinguish SQL error classes (QM-19, DSL-KERNEL K8 one handler)" twin)
  (binder-fail-arg "err-cooccur" "~a: the (on (sql-err ~a)) binder is read outside a (cause ~a) fail argument (QM-19)" no-schema "Shen types no fail argument (known k-binder-fail-arg)")
  (err-cooccur-map "err-cooccur" "~a: ~a" no-schema "q-rules' err-cooccur over the reachable classes and the sql-errors map: Racket-only (DSL-KERNEL K9 op-level checks; known k-unmapped-class)")
  (on-env-unknown "error-case" "~a: on-env ~a: no such env-outcome" no-schema "the Shen tx rule does not read on-env names (known k-on-env-unknown)")
  (collect-one-error "error-case" "~a: collect-errors ~a: its checks fail with ~a (one error expected)" no-schema "collect-errors is PROPOSED, drafts only (OPEN 6; known k-collect-one-error)")
  ;; queries
  (no-query "query" "~a: no such query ~a" twin)
  (query-arity "query" "~a: query ~a takes ~a params, given ~a" twin)
  ;; DML, savepoints, locks
  (no-table "dml" "~a: no such table ~a" twin)
  (no-column "dml" "~a: table ~a has no column ~a" twin)
  (dml-outside-tx "dml" "~a: ~a ~a outside a transaction" twin)
  (bad-clause "dml" "~a: ~a ~a: bad clause ~s" twin)
  (bad-on "dml" "~a: bad on clause ~s" twin)
  (sp-outside-tx "dml" "~a: ~a outside a transaction" twin)
  (no-lock "lock" "~a: no such lock-decl ~a" twin)
  (lock-outside-tx "lock" "~a: lock ~a outside a transaction (A2)" twin)
  (lock-after-read-view "sql-snapshot" "~a: lock ~a follows the transaction's read view (sql-snapshot at the first in-transaction read) on a dry=~a path, and no legacy-snapshot declares it (C4)" no-schema "QM-48 / C4: op-elab's (DSL-KERNEL K13: lock-before-MAX is checked by op-elab; known k-snapshot)")
  (swallow-catches "swallow" "~a: swallow catches ~s" twin)
  ;; statements and responses
  (not-elaborated "statement" "~a: statement not elaborated by op-elab: ~s" twin)
  (no-body "statement" "~a: no body" no-schema "an op with no body: the Shen macro expands only ops with a body, and the module then fails to load (ERROR, never a verdict)")
  (respond-in-tx "respond" "~a: respond inside an open transaction" no-schema "Shen's respond needs only I : open (known k-respond-in-tx, for a ruling)")
  (or-falls-through "respond" "~a: an `or` arm falls through (it must end in fail, abort or respond) (dry=~a)" twin)
  (err-phase "err-phase" "~a: ~a at (err D): after an SQL error only fail, abort or rollback-to (DSL-KERNEL K8, A6)" twin)
  (a6-continue "respond" "~a: A6: an (on (sql-err s)) arm that continues must start with rollback-to (dry=~a)" twin)
  (no-response "respond" "~a: a path ends without respond or fail (dry=~a)" twin)
  ;; the machine: guards on op-elab's own output, and the exploration bounds
  (slot-emit "slot-link" "~a pc ~a: request ~a carries emit tokens ~s (exactly its own expected)" no-schema "the emit <-> request-slot link holds on op-elab's output by construction (G2-34 RECORD; OE-SLOT1 is its control); no DSL text reaches it")
  (slot-row "slot-link" "~a pc ~a: emit tokens ~s on a row whose request ~s is no port request" no-schema "as slot-emit")
  (bound-states "bound" "~a: more than ~a path states" no-schema "an exploration bound, not a language rule")
  (bound-flags "bound" "~a: ~a flags (at most 12 are quantified)" no-schema "an exploration bound, not a language rule")
  ;; the phase judgment: protocol-rules' check-protocol on every path (EM-01, EM-07, EM-LP1)
  (phase-wrap "phase" "~a: ~a on ~s" twin)))
