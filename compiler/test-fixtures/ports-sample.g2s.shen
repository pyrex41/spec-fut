\\ ports-sample.g2s.shen -- the G2-29 sample ports in the DSL (G2S-DAG row G2-29). tcb-report class: out
\\ (test input). FG-shaped and synthetic (G2-DAG §0.8 lane rule): the real v3 catalogue E1-E12 is fg-f4's.
\\ compiler/test-fixtures/effect-sig-test.rkt reads it with dsl-read and requires effect-sig's S-IR
\\ conversion to equal compiler/test-fixtures/ports-sample.json, which effect-sig validates.
(spec-module ports-sample (language g2s 1) (draft))

(port flags (kind control-read) (sync sync)
  (op enabled (in flag-key) (out bool))
  (phase pre-tx in-tx) (failure (default false)) (memo per-request) (dry-run execute)
  (scope-key tenant) (domain (flag-key multi-equipment-issues sdlcd-2889)) (model flag-valuation)
  (verify forall-valuations))
(port clock (kind control-read) (sync sync) (op now (in unit) (out instant)) (phase pre-tx)
  (failure (propagate 500)) (memo per-request) (dry-run execute) (scope-key tenant) (model kv-with-ttl)
  (verify forall-valuations))
(port rate-limit (kind consume-decide) (sync sync)
  (op take (in bucket-key) (out bool) (max-per-step 1))
  (phase pre-tx) (failure (fail-open true)) (idempotency none) (dry-run execute)
  (scope-key (oauth-client tenant)) (delivery at-most-once) (model token-bucket) (verify (bounded 3)))
(port audit (kind append) (sync async)
  (op api-write (in audit-doc) (out unit) (max-per-step 1))
  (phase post-handler in-handler) (failure swallow) (idempotency none) (dry-run suppress)
  (scope-key tenant) (delivery best-effort) (crash-points (response-before-append)) (model append-log)
  (verify forall-valuations))
(port issue-events (kind enqueue) (sync async)
  (op created (in (record (issue-id issue-id) (project project-id))) (out unit) (max-per-step 1))
  (phase post-commit) (legacy-phase in-tx) (failure swallow) (requires-sweeper true)
  (idempotency (key issue-id) (window-s 600)) (dry-run suppress) (scope-key (tenant project))
  (delivery at-least-once) (crash-points (enqueue-before-commit) (commit-after-enqueue))
  (model scripted-fanout) (verify forall-valuations))

\\ The C7 numbering lock (rev2 A2, Critic C2): server scope, so it crosses tenant databases.
\\ The legacy application's Issue::modify() takes the same name family: an external
\\ participant, handed to G2E.
(lock-decl issue-seq (template "fg:issue-seq:%d" project-id) (timeout-s 30) (scope server)
  (lifetime outermost-tx) (reentrant counted)
  (participants (external legacy-app "Issue::modify()" (handed-to g2e)))
  (sqlite unsupported))
