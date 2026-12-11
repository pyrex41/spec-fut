\\ c7-shaped.g2s.shen -- the synthetic C7-shaped spec module (G2S-11; G2S-DAG.md section 3, row G2S-11).
\\ POST /api/v3/project/{project_id}/issues, as-is, completed from the DSL-KERNEL K12 excerpt.
\\ tcb-report class: spec-source (a hash-pinned evidence input, not code; G2S-06a').
\\
\\ SYNTHETIC. This module is spec-fut's language example and test input, not fg-f4's v3 module (lane
\\ rule, DECIDE.md orchestrator rulings): every declaration is local, there are no imports, and the
\\ v3 catalogue (v3-common, v3-issues-common) stays fg-f4's. Column facts use the M1a (columns ...)
\\ provision until q-import (G2-19) emits them from the hash-pinned schema (K4).
\\ It is a (draft): collect-errors is PROPOSED (D-OPEN 6, erratum E8), so CV-2 admits it only here.
\\ Nothing in it is evidence. At M1a it must pass the G2S-02 lint and the G2S-03 Shen typecheck; G-READ,
\\ check and prove arrive at M1b / M2 / M3 (G2S-04a, G2S-07, G2S-08).
\\
\\ Rulings this module follows (G2S-LANGUAGE.md has the citations):
\\   CR-11b / E9   pipeline: authenticate -> permission -> dry-run[rate-limit, scope, audit, controller]
\\   OPEN 7 / E7   the webhook path is explicit statements in the issue tx; queue delivery is the port
\\   E5            (swallow (as tag) (catches sql|throwable) (default v e) ...); a name read after a
\\                 swallow has a default (SW-2); an env outcome a swallow catches is a legacy hole (SW-1)
\\   E6            lh-wh-swallowed-deadlock: (post-state tx-lost (continue autocommit)), closing commit
\\                 -> no-active-transaction -> 500
\\   E10           (requires dev-...): dev-wh-deadlock requires dev-4224 (DEVC-1)
\\   DECIDE 12-10  DML: (update-present NAME TABLE (where P) (assign (COL E) ...)); a bare name that is both a
\\                 column of TABLE and in scope is REJECTed, spelled (col C) / (arg X) (rulings 12-10b, 12-10c)
\\   DECIDE fg-f4  validation userMessage = every error joined "\n"; LOST-2: a lost tx's continuation
\\                 re-checks constraints, so a write whose FK names a discarded row never persists (n8)
\\   N3 N4 N8      no (error ...), val, from-instant, decode-vocab (empty ...); lr-11 linked from the
\\                 refine; every body text trimmed; description required
\\ Language gaps, each written around with existing rows and listed in G2S-LANGUAGE.md section 7:
\\   G1  pipeline-actor (CR-16): the actor is the `auth` port read below
\\   G2  pipeline-dry-run: an op body cannot read the dry-run state, so the webhook statements are not
\\       silenced under dry-run (as-is they are: IssueWebhookObserver.php:157-161); the outer tx rolls
\\       them back and `issue-events` drops the kick (dry-run suppress)
\\   G3  from-instant: issue.created/modified are not written here
\\   G4  op iteration (rev2-OPEN 4): the per-subscription loop is unrolled to at most one active and one
\\       paused subscription (synthetic schema assumption, stated on webhook_subscriptions)
\\   G5  the orphan-subscription UPDATE (SubscriptionOwnership.php:98-99, :133-152) is written in the
\\       ruled spelling (DECIDE orchestrator rulings 2026-12-10, 12-10b, 12-10c): `project_id` is both a
\\       webhook_subscriptions column and an op input, so the input is spelled (arg project_id) and the
\\       column (col orphan_of) (control G5-AMB writes it bare). Which subscriptions are orphaned is decided by the cross-connection ownership read
\\       (G6); the synthetic column orphan_of stands in for its result, and the subscription reads
\\       take only owned rows, so an orphan is never dispatched (:91-96). `(where (= (col orphan_of)
\\       (arg project_id)))` is one comparison on purpose: each extra 3VL conjunct before a typing
\\       failure multiplies the Shen search, and the Doc-3/Doc-4/SW-2 controls must still REJECT
\\       within 3M inferences (measured; G2S-11 RECORD)
\\   G6  cross-connection ownership read (SubscriptionOwnership.php:54-77): G2-34 / G2E
\\   G7  the priority default ladder is the codec registry entry priority-default-ladder (G2-30a)
\\   G8  fk-under-tx-lost (fg-f4 KERNEL-GAP, EQUIPMENT-PORT): the M1a column provision has no foreign-key
\\       clause. The FK issue_followers.issue_id -> issue.id is a schema fact that q-import (G2-19, K4)
\\       emits from the pinned schema; until then LOST-2 (n8, second conjunct) is expressed, not decided

(spec-module c7-shaped (language g2s 1) (draft))

\\ ================================================================== types
(type project-id (newtype (int 32 signed (min 1))))
(type user-id (newtype (int 32 signed (min 1))))
(type issue-id (newtype (int 32 signed (min 1))))
(type company-id (newtype (int 32 signed (min 1))))
(type sub-id (newtype (int 32 signed (min 1))))
(type seq-num (int 32 signed))                                        \\ issue.seq_num int NOT NULL
(type proj-seq (int 32 signed))                                       \\ issue.proj_seq_num int NULL
(type sub-ref (int 32 signed))                                        \\ webhook_events.webhook_subscription_id
(type issue-status-code (int 8 signed))
(type issue-priority (int 8 signed))
(type issue-code (text (len 10 char) utf8mb4 utf8mb4_unicode_ci))
(type issue-name-text (text (len 127 char) utf8mb4 utf8mb4_unicode_ci))
(type text127 (text (len 127 char) utf8mb4 utf8mb4_unicode_ci))
(type text128 (text (len 128 char) utf8mb4 utf8mb4_unicode_ci))
(type text255 (text (len 255 char) utf8mb4 utf8mb4_unicode_ci))
(type text8191 (text (len 8191 char) utf8mb4 utf8mb4_unicode_ci))
(type lessons-label (text (len 255 char) utf8mb4 utf8mb4_unicode_ci))
(type uuid-text (text (len 36 char) utf8mb4 utf8mb4_unicode_ci))
(type event-type (text (len 64 char) utf8mb4 utf8mb4_unicode_ci))
(type bool01 (bool strict01))
(type ymd (date))
(type permission-name (enum (storage int) (issue-show-draft 1)))
(type row-state (enum (storage int) (active 1) (inactive 0) (deleted -1) (archived -2)
                      (imported -3) (service-user -4) (procore-user -6)))   \\ State.php:16-22
(type sub-status (enum (storage int) (active 1) (paused 2) (disabled 3)))
(type wh-event-status (enum (storage int) (pending 1) (held 2)))

\\ ================================================================== errors, outcomes, session
(http-error unauthorized (status 401))
(http-error not-found-mw (status 404))
(http-error not-found-ctl (status 404))
(http-error forbidden-project (status 403))
(http-error rate-limited (status 429))
(http-error insufficient-scope (status 403))
(http-error validation (status 400))   \\ E8, DECIDE "fg-f4 additions": userMessage = every error joined "\n", not the first
(http-error db-rejected (status 400))
(http-error write-conflict (status 409))
(http-error lock-busy (status 422))                                   \\ E1: busy-body envelope
(http-error server-error (status 500))
(sql-errors db-rejected (too-long bad-string not-null out-of-range bad-date dup-key fk-missing bad-param))
(env-outcome deadlock (post-state tx-rolled-back) (map write-conflict))
(env-outcome lock-wait-timeout (post-state stmt-rolled-back) (map write-conflict))
\\ E6: a 1213 caught by a (catches throwable) webhook swallow. The server has rolled back the whole tx
\\ (the issue row included); later statements run in autocommit against the rolled-back state, with
\\ constraints re-checked; the closing commit then raises no-active-transaction (ManagesTransactions.php:45).
(env-outcome wh-swallowed-deadlock (post-state tx-lost (continue autocommit)) (map no-active-transaction))
(env-outcome no-active-transaction (post-state tx-lost) (map server-error))
(session s0 (server "8.0.46") (charset utf8mb4) (collation utf8mb4_unicode_ci) (sql-mode strict)
  (time-zone "+00:00") (isolation repeatable-read) (max-execution-time 0) (prepares emulated) (status assumed))
(tenant-param has-issue-name-unique (bool))
(lock-decl seq-lock (template "fg:issue-seq:~a" project-id) (timeout-s 30) (scope server)
  (lifetime outermost-tx) (reentrant counted) (sqlite unsupported))

\\ ================================================================== tables (M1a column provision)
(table issue (db tenant)
  (columns (id issue-id not-null) (project_id project-id not-null) (uuid uuid-text null)
           (name issue-name-text null) (seq_num (int 32 signed) not-null) (proj_seq_num (int 32 signed) null)
           (sort_code text127 null) (state (int 8 signed) not-null) (status issue-status-code null)
           (priority issue-priority not-null) (description text8191 null) (lessons_learned lessons-label null)
           (created_by_user_id user-id null) (reported_by user-id null) (reported_on ymd not-null))
  (refine (state row-state (legacy lr-11)) (seq_num seq-num) (proj_seq_num (option proj-seq))
          (uuid (option uuid-text)) (name (option issue-name-text)) (sort_code (option text127))
          (status (option issue-status-code)) (description (option text8191))
          (lessons_learned (option lessons-label)) (created_by_user_id (option user-id))
          (reported_by (option user-id)))
  (context (project-key project_id)))
(table project (db tenant)
  (columns (id project-id not-null) (default_issue_status text128 not-null) (default_issue_code issue-code not-null)
           (show_issue_lessons_learned bool not-null) (cx_company_id company-id null))
  (refine (show_issue_lessons_learned bool01) (cx_company_id (option company-id))))
(table issue_status (db tenant)
  (columns (project_id project-id not-null) (label text255 not-null) (code issue-status-code not-null)))
(table issue_priority (db tenant)
  (columns (project_id project-id not-null) (label text255 not-null) (code issue-priority not-null)))
\\ [synthetic] at most one active and one paused subscription per project (G4). orphan_of stands in for
\\ the fg-config ownership read (G5, G6): the subscription's project when its owning OAuth client no
\\ longer exists or is revoked, else NULL. The subscription reads take owned rows only (orphan_of NULL)
(table webhook_subscriptions (db tenant)
  (columns (id sub-id not-null) (project_id project-id not-null) (status sub-status not-null)
           (orphan_of project-id null) (paused_reason text255 null))
  (refine (orphan_of (option project-id)) (paused_reason (option text255))))
(table webhook_events (db tenant)
  (columns (id (int 64 signed) not-null) (webhook_subscription_id sub-ref not-null) (issue_id issue-id not-null)
           (event_type event-type not-null) (status wh-event-status not-null)))
\\ [synthetic] LOST-2 (DECIDE "fg-f4 additions after fe5632d5", tx-lost refinement): a continuation write
\\ that references the issue row through a foreign key, issue_followers.issue_id -> issue.id (G8). It
\\ mirrors the equipment dry-run inheritance writes (EQUIPMENT-PORT lh-eq-inherit-deadlock), not C7 PHP.
\\ Unlike webhook_events.issue_id (a payload id with no FK, so the G2-39 ghost rows persist), a row here
\\ fails 1452 on a lost tx's autocommit continuation, because the issue row was rolled back.
(table issue_followers (db tenant)
  (columns (issue_id issue-id not-null) (user_id user-id not-null)))

(legacy lr-11 issue (in state (lits 1 0 -1 -2 -3 -4 -6)) refuse
  (why "State.php:16-22; issue.state tinyint NOT NULL DEFAULT '0' admits other values"))
(legacy lr-09c project (like-param-refined default_issue_code) refuse
  (why "IssueRepository.php:1417 LIKE '%code%' with the code unescaped: % and _ in a code are wildcards"))

\\ ================================================================== ports
(port auth (kind control-read) (sync sync)                           \\ G1: the pipeline actor (resolveActor)
  (op actor (in unit) (out user-id)) (phase pre-tx) (failure (propagate 500)) (memo per-request)
  (dry-run execute) (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))
(port flags (kind control-read) (sync sync)                          \\ FeatureFlag::enabled
  (op enabled (in (record (key text255) (company (option company-id)) (project (option project-id)))) (out bool))
  (phase pre-tx in-tx) (failure (propagate 500)) (memo per-request) (dry-run execute)
  (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))
(port clock (kind control-read) (sync sync) (op now (in unit) (out instant)) (phase pre-tx)
  (failure (propagate 500)) (dry-run execute) (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))
(port entropy (kind control-read) (sync sync) (op uuid4 (in unit) (out uuid-text)) (phase pre-tx)
  (failure (propagate 500)) (dry-run execute) (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))
(port access (kind control-read) (sync sync)                         \\ Laratrust hasPermission; memo per request [I]
  (op has-permission (in (record (user user-id) (perm permission-name))) (out bool))
  (phase pre-tx in-tx) (failure (propagate 500)) (memo per-request) (dry-run execute)
  (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))
(port feature-config (kind control-read) (sync sync)                 \\ FeatureConfigManager::getConfigProperty
  (op issue-management-on (in project-id) (out bool)
      (codec (php-json-decode general-config (on-invalid no-keys)) (php-loose-eq 1)))
  (phase pre-tx) (failure (propagate 500)) (memo per-request) (dry-run execute)
  (scope-key project) (model kv-with-ttl) (verify forall-valuations))
\\ E7: queue delivery (DeliverWebhook to redis) is the effect port; the SQL around it is in the op.
(port issue-events (kind enqueue) (sync async)
  (op created (in (record (issue-id issue-id))) (out unit))
  (phase post-commit) (legacy-phase in-tx)                            \\ as-is: enqueued before commit
  (failure swallow) (requires-sweeper true)                           \\ rev2-OPEN 7: plain reading; lh-wh-lost-kick
  (idempotency none) (dry-run suppress) (scope-key (tenant project))
  (delivery best-effort) (domain (issue-id 1 2))
  (model scripted-fanout)
  (crash-points (enqueue-before-commit) (commit-after-enqueue))
  (verify forall-valuations))

\\ ================================================================== queries
(qfn draft-visible ((r issue) (actor user-id) (show bool))           \\ Issue.php:427-441
  (or show (or (> r.status 0) (and (= r.status 0) (or (= r.created_by_user_id actor) (= r.reported_by actor))))))

(query q-project-c7 (db tenant) (params (p project-id))
  (body (select (where (from project pr) (= pr.id p))
                (default_issue_status pr.default_issue_status) (show_ll pr.show_issue_lessons_learned)))
  (result (record (default_issue_status text128 always) (show_ll bool always))) (cardinality zero-or-one))
(query q-project-code (db tenant) (params (p project-id))
  (body (select (where (from project pr) (= pr.id p)) (code pr.default_issue_code)))
  (result (record (code issue-code always))) (cardinality zero-or-one))
(query q-status-workflow (db tenant) (params (p project-id))
  (body (select (where (from issue_status s) (= s.project_id p)) (label s.label) (code s.code)))
  (result (record (label text255 always) (code issue-status-code always))) (cardinality many))
(query q-priority-list (db tenant) (params (p project-id))
  (body (select (where (from issue_priority s) (= s.project_id p)) (label s.label) (code s.code)))
  (result (record (label text255 always) (code issue-priority always))) (cardinality many))
(query q-max-seq-visible (db tenant) (params (p project-id) (code issue-code) (actor user-id) (show bool))
  (body (group (where (from issue i) (and (= i.project_id p) (contains i.name code)
                                          (= i.state (enum row-state active)) (draft-visible i actor show)))
               (keys) (aggs (m (max i.seq_num)))))
  (result (record (m (option seq-num) nullable))) (cardinality one))       \\ IssueRepository.php:1414-1421
(query q-max-pseq-visible (db tenant) (params (p project-id) (actor user-id) (show bool))
  (body (group (where (from issue i) (and (= i.project_id p) (= i.state (enum row-state active)) (draft-visible i actor show)))
               (keys) (aggs (m (max i.proj_seq_num)))))
  (result (record (m (option proj-seq) nullable))) (cardinality one))     \\ IssueRepository.php:1423-1429
(query q-issue-by-id (db tenant) (params (id issue-id))
  (body (select (where (from issue i) (= i.id id)) (id i.id) (reported_on i.reported_on)))
  (result (record (id issue-id always) (reported_on ymd always))) (cardinality zero-or-one))
\\ the observer's tenant read (IssueWebhookObserver.php:181-196): no row or NULL -> 0 (:190-192); MAX over
\\ zero-or-one row gives exactly one row whose m is none in both cases
(query q-project-tenant (db tenant) (params (p project-id))
  (body (group (where (from project pr) (= pr.id p)) (keys) (aggs (cx (max pr.cx_company_id)))))
  (result (record (cx (option company-id) nullable))) (cardinality one))
(query q-active-sub (db tenant) (params (p project-id))
  (body (group (where (from webhook_subscriptions s) (and (= s.project_id p) (= s.status (enum sub-status active)) (is-null s.orphan_of)))
               (keys) (aggs (sid (max s.id)))))
  (result (record (sid (option sub-id) nullable))) (cardinality one))
(query q-paused-sub (db tenant) (params (p project-id))
  (body (group (where (from webhook_subscriptions s) (and (= s.project_id p) (= s.status (enum sub-status paused)) (is-null s.orphan_of)))
               (keys) (aggs (sid (max s.id)))))
  (result (record (sid (option sub-id) nullable))) (cardinality one))
\\ dev-4228-fix's queries: every row of the project, every state and status
(query q-max-seq-all (db tenant) (params (p project-id) (code issue-code) (actor user-id) (show bool))
  (body (group (where (from issue i) (and (= i.project_id p) (contains i.name code))) (keys) (aggs (m (max i.seq_num)))))
  (result (record (m (option seq-num) nullable))) (cardinality one))
(query q-max-pseq-all (db tenant) (params (p project-id) (actor user-id) (show bool))
  (body (group (where (from issue i) (= i.project_id p)) (keys) (aggs (m (max i.proj_seq_num)))))
  (result (record (m (option proj-seq) nullable))) (cardinality one))

(asis-equiv ae-max-desc-first
  (php "where(...)->orderBy(c,'desc')->first(); (int)$row->c, or 0 when no row" (cite "IssueRepository.php:1414-1429; IssueSequenceAllocator.php:146-165"))
  (spec (q-max-seq-visible q-max-pseq-visible))
  (why "NULLs sort last under DESC, so the first row holds MAX(c); no row or an all-NULL column gives (int)null + 1 = 1 = next-*(none)")
  (corpus c7-max-vs-desc-first))
(asis-equiv ae-code-twice
  (php "defaultIssueCode() read in reserve() and again in highestSeqNum()" (cite "IssueSequenceAllocator.php:110, :155"))
  (spec (read-one code q-project-code (project_id)))
  (why "both reads run in one transaction under REPEATABLE READ after the same snapshot point, so they agree [I]")
  (corpus c7-code-twice))

\\ ================================================================== functions
(defn next-seq                                                        \\ PHP: (int)MAX + 1; (int)null + 1 = 1
  {(option seq-num) --> i64}
  [none]   -> 1
  [some M] -> (add M 1))                                              \\ exact int64; 2^31 reaches the insert as 1264
(defn next-pseq
  {(option proj-seq) --> i64}
  [none]   -> 1
  [some M] -> (add M 1))
(defn has-sub
  {(option sub-id) --> boolean}
  [none]   -> false
  [some S] -> true)
(defn sub-or-zero
  {(option sub-id) --> i64}
  [none]   -> 0
  [some S] -> S)
(defn has-text                                                        \\ Laravel `required` after TrimStrings + ConvertEmptyStringsToNull
  {(option text8191) --> boolean}
  [none]   -> false
  [some X] -> true)

(formatter issue-name ((code issue-code) (seq i64)) issue-name-text
  (concat code "-" (pad-left-nontrunc (to-text seq) 3 "0")) (max-chars 31))   \\ 10 + 1 + 20 <= varchar(127)
(formatter sort-code ((code issue-code) (seq i64)) text127
  (concat code "-" (pad-left-nontrunc (to-text seq) 4 "0")) (max-chars 31))

\\ ================================================================== templates
(syntax (c7-numbering Gate MaxSeqQ MaxPseqQ)                         \\ IssueSequenceAllocator.php:100-207
  (seq (when Gate (lock got seq-lock project_id) (unless (some-is got 1) (fail lock-busy)))
       (read-one code q-project-code (project_id) (or (fail server-error)))
       (read-one ms MaxSeqQ (project_id code.code actor show))
       (read-one mp MaxPseqQ (project_id actor show))
       (let seq  (next-seq ms.m))
       (let pseq (next-pseq mp.m))))

\\ E7, the reads: IssueWebhookObserver::created -> WebhookEventListener (in the issue tx). The tenant read
\\ is outside every catch, so its failure leaves the tx as-is (E5: 400/409 via the handler); the
\\ subscription SELECT is caught (WebhookEventListener.php:130). Consistent reads take no row locks [I].
(syntax (c7-webhook-scan)
  (seq
    (read-one tn q-project-tenant (project_id))
    (let-port wh flags enabled (record (key "api-v3-webhook-delivery") (company tn.cx) (project (some project_id))))
    (swallow (as wh-subscriptions) (catches throwable) (default sa none) (default sp none)
      (read-one ra q-active-sub (project_id))
      (read-one rp q-paused-sub (project_id))
      (let sa ra.sid)
      (let sp rp.sid))))

\\ E7, the writes: one webhook_events row per live subscription, paused ones `held` and never enqueued;
\\ the enqueue is in the same catch as its INSERT (WebhookEventListener.php:145-157; WebhookDispatcher.php:58-78).
\\ Catch is (catches throwable) as-is; Kick is the in-tx enqueue (both replaced by deviations below).
\\ Catch also guards the synthetic follower write that ends the template (LOST-2, outside `(when wh ...)`).
(syntax (c7-webhook-dispatch Catch IssueId Kick)
  (seq
    (when wh
      \\ G5: the orphan UPDATE (SubscriptionOwnership.php:98-99, :133-152), in its own catch (:149), after the
      \\ reads and before any dispatch. A bare `project_id` would be g2s.dml.ambiguous-name: it is a
      \\ webhook_subscriptions column and an op input (DECIDE ruling 2026-12-10b, 12-10c), hence (arg ...)
      (swallow (as wh-orphan-update) Catch
        (update-present upd webhook_subscriptions
          (where (= (col orphan_of) (arg project_id)))
          (assign (status (enum sub-status disabled))
                  (paused_reason (some "Owning OAuth client no longer exists or has been revoked.")))))
      (when (has-sub sa)
        (swallow (as wh-dispatch-active) Catch
          (insert wa webhook_events
            (values (webhook_subscription_id (sub-or-zero sa)) (issue_id IssueId) (event_type "issue.created")
                    (status (enum wh-event-status pending))))
          Kick))
      (when (has-sub sp)
        (swallow (as wh-dispatch-paused) Catch
          (insert wp webhook_events
            (values (webhook_subscription_id (sub-or-zero sp)) (issue_id IssueId) (event_type "issue.created")
                    (status (enum wh-event-status held)))))))
    \\ [synthetic] LOST-2's continuation write (G8): after a lost tx it runs in autocommit, fails its FK
    \\ to the rolled-back issue row (1452, fk-missing) and is swallowed, so nothing of it persists. Under
    \\ Catch as-is (Throwable, as eq's per-template catch) a 1213 here loses the tx (500), a 1205 only the
    \\ statement (lh-follow-swallowed-deadlock / -lock-wait). It is here, not in the op, so that the op
    \\ text holds (catches throwable) exactly once (K11) and dev-wh-deadlock narrows it with the rest
    (swallow (as follow-reporter) Catch
      (insert fw issue_followers (values (issue_id IssueId) (user_id actor))))))

\\ ================================================================== the op
(op c7-create-issue
  (route post "/api/v3/project/{project_id}/issues" (constraint project_id "[0-9]+"))
  (pipeline (authenticate public-api (on-fail unauthorized))
            (permission project_id (on-missing not-found-mw) (on-forbidden forbidden-project) (via access-cache))
            (dry-run (header "X-FG-Dry-Run") (outer-tx))
            (rate-limit oauth-client (on-deny rate-limited))
            (scope "issues:write" (on-fail insufficient-scope))
            (audit api-write))
  (input (project_id project-id (in path))
         (description (option text8191) (in body) (decode trim empty-to-null))
         (status (option text255) (in body) (decode trim empty-to-null php-empty-to-null))
         (priority (option text255) (in body) (decode trim empty-to-null php-empty-to-null (default-codec priority-default-ladder)))
         (lessons_learned (option lessons-label) (in body) (decode trim empty-to-null)))
  (body
    (let-port actor auth actor unit)
    (read-one pr q-project-c7 (project_id) (or (fail not-found-ctl)))
    (let-port im feature-config issue-management-on project_id)
    (let-port show access has-permission (record (user actor) (perm (enum permission-name issue-show-draft))))
    (let-port fa flags enabled (record (key "multi-equipment-issues") (company none) (project (some project_id))))
    (let-port fb flags enabled (record (key "sdlcd-2889-renumber-observations") (company none) (project (some project_id))))
    (let-port now clock now unit)
    (let-port uid entropy uuid4 unit)
    (collect-errors v
      (check description
        (unless (has-text description) (fail validation (field description) (rule required))))
      (check status
        (let label (get-or status pr.default_issue_status))
        (when (blank? label) (fail validation (field status) (rule required)))
        (decode-vocab st issue-status-code (trim label) (q-status-workflow project_id)
          (or (fail validation (field status) (rule not-supported)))))
      (check priority
        (decode-vocab pc issue-priority (get-or priority "") (q-priority-list project_id)
          (or (fail validation (field priority) (rule not-supported)))))
      (then
        (let ll (if (and pr.show_ll im) lessons_learned none))
        (tx (on-env deadlock) (on-env lock-wait-timeout)
          (c7-numbering (or fa fb) q-max-seq-visible q-max-pseq-visible)
          (insert ins issue
            (values (project_id project_id) (uuid (some uid)) (name (some (issue-name code.code seq))) (seq_num seq)
                    (proj_seq_num (some pseq)) (sort_code (some (sort-code code.code seq))) (state (enum row-state active))
                    (status (some st)) (priority pc) (description description) (lessons_learned ll)
                    (created_by_user_id (some actor)) (reported_by (some actor))
                    (reported_on (today-of now)))
            (on (sql-err s) (fail db-rejected (cause s))))
          (c7-webhook-scan)
          \\ the synthetic follower write (LOST-2) is the template's last statement, under the same Catch
          (c7-webhook-dispatch (catches throwable) ins.last-id
            (emit issue-events created (record (issue-id ins.last-id)) (phase legacy-in-tx))))
        (read-one created q-issue-by-id (ins.last-id) (or (fail server-error)))
        (respond 201 created.id (serialize (reported_on f1-ymd) (created_at f2-iso-zulu)))))))

(legacy-snapshot c7-create-issue dry-run (why "the dry-run outer tx may take its read view before GET_LOCK (C4) [I]; nothing persists"))

\\ ================================================================== legacy holes
(legacy-hole sdlcd-4228 (ticket tbd) (summary "number reused after soft-delete; unlocked MAX+1 race with flags off"))
(legacy-hole lh-nonactive (ticket tbd) (summary "an INACTIVE (column default), ARCHIVED, IMPORTED, SERVICE_USER or PROCORE_USER row holds the max"))
(legacy-hole d-g03 (ticket tbd) (summary "another user's draft or a NULL-status row holds the max"))
(legacy-hole lh-wh-swallowed-deadlock (ticket tbd)
  (summary "env-outcome wh-swallowed-deadlock: a 1213 at a webhook_events INSERT or at the orphan UPDATE is caught by the Throwable catch (WebhookEventListener.php:150; SubscriptionOwnership.php:149); the tx is lost, later statements autocommit, the closing commit is no-active-transaction -> 500 (G2-39 probe, trace issues.post.webhook.deadlock-at-event-insert)"))
(legacy-hole lh-wh-swallowed-lock-wait (ticket tbd)
  (summary "a 1205 at a webhook_events INSERT or at the orphan UPDATE is caught by the same catch; only that statement is rolled back (S0 innodb_rollback_on_timeout OFF, an assumption) and the op continues"))
(legacy-hole lh-follow-swallowed-deadlock (ticket tbd)
  (summary "[synthetic, LOST-2] a 1213 at the follower INSERT is caught by its Throwable catch; the tx is lost and the closing commit is no-active-transaction -> 500 (mirrors lh-eq-inherit-deadlock)"))
(legacy-hole lh-follow-swallowed-lock-wait (ticket tbd)
  (summary "[synthetic, LOST-2] a 1205 at the follower INSERT is caught by the same catch; only that statement is rolled back and the op continues (mirrors lh-eq-inherit-lock-wait)"))
(legacy-hole lh-wh-lost-kick (ticket tbd) (summary "a swallowed enqueue failure leaves a pending webhook_events row with no job; nothing re-drives it"))
(legacy-hole lh-wh-ghost-job (ticket tbd) (summary "the in-tx enqueue survives a later rollback: a job for a row that never committed"))

\\ ================================================================== deviations
(deviation dev-4228-fix (of c7-create-issue) (status approved) (owner fg-f4)
  (replace (c7-numbering (or fa fb) q-max-seq-visible q-max-pseq-visible) (c7-numbering true q-max-seq-all q-max-pseq-all))
  (why "lock always; MAX over every row of the project in every state and status (pilot AX-LOCK, AX-SLOT)"))
(deviation dev-4224 (of c7-create-issue) (status approved) (owner fg-f4)
  (replace (emit issue-events created (record (issue-id ins.last-id)) (phase legacy-in-tx))
           (let kick-after-commit true))
  (replace (respond 201 created.id (serialize (reported_on f1-ymd) (created_at f2-iso-zulu)))
           (seq (when (has-sub sa) (emit issue-events created (record (issue-id ins.last-id)) (phase post-commit)))
                (respond 201 created.id (serialize (reported_on f1-ymd) (created_at f2-iso-zulu)))))
  (why "dispatch after commit: no job for a rolled-back row (lh-wh-ghost-job)"))
\\ K11: (catches throwable) occurs once in the op, as c7-webhook-dispatch's Catch argument, so the replace
\\ narrows every Catch site of that template: the orphan UPDATE, both dispatch INSERTs and the synthetic
\\ follower write. The wh-subscriptions read swallow (c7-webhook-scan) is template text and stays Throwable
(deviation dev-wh-deadlock (of c7-create-issue) (status approved) (owner fg-f4) (requires dev-4224)
  (replace (catches throwable) (catches sql))
  (why "1213/1205 at a webhook statement reach the tx's on-env arms: 409, nothing persists; its no-job claim needs dev-4224 (DEVC-1). Synthetic widening: the same replace also narrows the follower write's catch (LOST-2 synthetic, not C7 PHP), beyond the approved webhook-statement scope"))

\\ ================================================================== invariants
(invariant n1-fresh-visible (about (op c7-create-issue)) (shape step)
  (assume (responds 201))
  (claim (forall-row r issue pre
           (implies (and (= r.project_id project_id) (= r.state (enum row-state active))
                         (true? (draft-visible r actor show)) (not-null r.proj_seq_num))
                    (true? (< r.proj_seq_num pseq)))))
  (expect pass))
(invariant n2-collisions-only-with-hidden-rows (about (op c7-create-issue)) (shape step)
  (assume (responds 201))
  (claim (forall-row r issue pre
           (implies (and (= r.project_id project_id) (true? (= r.proj_seq_num pseq)))
                    (not (and (= r.state (enum row-state active)) (true? (draft-visible r actor show)))))))
  (expect pass))
(invariant n3-proj-seq-unique-naive (about (op c7-create-issue)) (shape inductive)
  (relies lr-11)
  (claim (unique issue (group project_id) (key proj_seq_num) (where (not-null proj_seq_num))))
  (expect (counterexample
    (witness sdlcd-4228   (exists-row r issue pre (and (= r.project_id project_id) (true? (= r.proj_seq_num pseq))
                                                       (= r.state (enum row-state deleted)))))
    (witness lh-nonactive (exists-row r issue pre (and (= r.project_id project_id) (true? (= r.proj_seq_num pseq))
                                                       (in r.state (enum row-state inactive) (enum row-state archived)
                                                                   (enum row-state imported) (enum row-state service-user)
                                                                   (enum row-state procore-user)))))
    (witness d-g03        (exists-row r issue pre (and (= r.project_id project_id) (true? (= r.proj_seq_num pseq))
                                                       (= r.state (enum row-state active)) (not (true? (draft-visible r actor show)))))))))
(invariant n4-name-unique-when-indexed (about (op c7-create-issue)) (shape inductive)
  (assume (tenant-param has-issue-name-unique))
  (claim (unique issue (group project_id) (key name) (where (not-null name))))
  (expect pass))
(invariant n5-stuck-400 (about (op c7-create-issue)) (shape step)
  (assume (and (tenant-param has-issue-name-unique) (reaches insert ins)
               (exists-row r issue pre (and (= r.project_id project_id) (true? (= r.name (issue-name code.code seq)))))))
  (claim (and (responds-error db-rejected) (= (rows issue post) (rows issue pre))))
  (expect pass))
(invariant n6-target-unique (about (op c7-create-issue (deviation dev-4228-fix))) (shape inductive)
  (claim (unique issue (group project_id) (key proj_seq_num) (where (not-null proj_seq_num))))
  (expect pass))
(invariant n7-no-race (about (ops c7-create-issue c7-create-issue)) (shape trace)
  (claim (unique issue (group project_id) (key proj_seq_num) (where (not-null proj_seq_num))))
  (expect (counterexample (witness sdlcd-4228 (flags-off fa fb)))))
\\ n8 also carries LOST-2 (DECIDE "fg-f4 additions after fe5632d5", tx-lost refinement; E6): the lost tx's
\\ continuation runs against the rolled-back state with constraints re-checked, so the follower row, whose
\\ FK names the discarded issue row (G8), never persists on an error response. A model where continuation
\\ writes commit regardless of FKs persists it after a swallowed deadlock at insert wa: the second conjunct
\\ FAILs (G2S-07 runs it, with the FK fact from q-import). The follower half is the only one a lost tx tests.
(invariant n8-error-leaves-issue-unchanged (about (op c7-create-issue)) (shape step)
  (assume (not (responds 201)))
  (claim (and (= (rows issue post) (rows issue pre))
              (= (rows issue_followers post) (rows issue_followers pre))))
  (expect pass))
\\ E6 as-is: the only way an error response leaves webhook_events changed is a swallowed env outcome that
\\ loses the tx before a dispatch INSERT runs, after which that INSERT autocommits (the G2-39 ghost rows):
\\ a loss at the orphan UPDATE lets wa and wp autocommit (a project with an active and no paused
\\ subscription reaches only wa), and a loss at wa lets wp autocommit. Both INSERTs are witnessed
(invariant n9-error-leaves-events-unchanged (about (op c7-create-issue)) (shape step)
  (assume (not (responds 201)))
  (claim (= (rows webhook_events post) (rows webhook_events pre)))
  (expect (counterexample (witness lh-wh-swallowed-deadlock (or (reaches insert wa) (reaches insert wp))))))
\\ E6 as-is: an error response after the paused INSERT ran is the lost tx's 500 (LOST-1's trace, G2S-07)
(invariant n10-lost-tx-500 (about (op c7-create-issue)) (shape step)
  (assume (and (reaches insert wp) (not (responds 201))))
  (claim (responds-error server-error))
  (expect pass))
\\ E10 / DEVC-1: under dev-wh-deadlock composed with the dev-4224 it requires, an error response never
\\ follows an enqueue. Without dev-4224 the active row's in-tx kick precedes a deadlock at the paused
\\ INSERT, which now reaches on-env (409): this claim FAILs (G2S-08 runs it).
(invariant n11-no-kick-on-error (about (op c7-create-issue (deviation dev-wh-deadlock))) (shape step)
  (assume (not (responds 201)))
  (claim (not (reaches emit issue-events)))
  (expect pass))

(lemma l1-max-plus-one-fresh (twin n1-fresh-visible) (uses q-max-axioms))
