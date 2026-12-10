\\ c5-probe.kx.shen -- G2S-03c fixture (tcb-report class: out; a test input, never evidence).
\\ The c5-list fixture (lang/shen/kx/c5-list.kx.shen, below its header) plus one probe op, probe-archive,
\\ whose tx writes the issue table with update-present (DECIDE ruling 2026-12-10 spelling): a plain
\\ update-present with assign and touch whose result is read (u.affected), and the G5 shape, an
\\ update-present inside (swallow (as tag) (catches throwable) ...). compiler/lang/g2s-kx.rkt --suite c7
\\ types it standalone with the pinned Shen and requires PASS, so g2s.op.probe-archive types.

(spec-module c5-list (language g2s 1))

(type project-id (newtype (int 32 signed (min 1))))
(type issue-id (newtype (int 32 signed (min 1))))
(type user-id (newtype (int 32 signed (min 1))))
(type row-state (enum (storage int) (active 1) (inactive 0) (deleted -1) (archived -2)
                      (imported -3) (service-user -4) (procore-user -6)))
(type issue-status-code (int 8 signed))
(type uuid-text (text (len 36 char) utf8mb3 utf8mb3_general_ci fixed (domain format-uuid)))
(type issue-code-text (text (len 127 char) utf8mb3 utf8mb3_general_ci))
(type created-at (datetime (fsp 0)))
(type text255 (text (len 255 char) utf8mb3 utf8mb3_general_ci))
(type page-limit (int 16 unsigned (min 1) (max 5000)))
(type issues-cursor (cursor issues-page (keys (created f8-cursor)) (scope project-id)))
(type issue-item (record (id issue-id always) (uuid (option uuid-text) nullable)
                         (issue_code (option issue-code-text) nullable) (created_at (option created-at) nullable)))

(database tenant (schema "inventory/schema.json" (sha256 "92a85ac94e5c0400f94d9851378c4742e37ef83f08b480b3950d0ca90a2f1afb")))
(table issue (db tenant)
  (columns (id issue-id not-null) (uuid uuid-text null) (name issue-code-text null) (status issue-status-code null)
           (state (int 8 signed) not-null) (project_id project-id not-null) (created created-at null)
           (created_by_user_id user-id null) (reported_by user-id null))
  (refine (state row-state (legacy lr-11)) (uuid (option uuid-text)) (name (option issue-code-text))
          (status (option issue-status-code)) (created (option created-at))
          (created_by_user_id (option user-id)) (reported_by (option user-id)))
  (context (project-key project_id)))
(legacy lr-11 issue (in state (lits 1 0 -1 -2 -3 -4 -6)) refuse (why "State.php:16-22"))
(legacy lr-12 issue (or (is-null uuid) (format uuid uuid)) quarantine (why "malformed uuid rows are dropped from data; cursors still advance"))

(port access (kind memo-read) (sync sync)
  (op has-permission (in (record (user user-id) (perm text255))) (out bool))
  (phase pre-tx) (failure (propagate 500)) (memo per-request) (dry-run execute)
  (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))
(port auth (kind control-read) (sync sync)
  (op actor (in unit) (out user-id)) (phase pre-tx) (failure (propagate 500)) (memo per-request)
  (dry-run execute) (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))

(http-error unauthorized (status 401))
(http-error not-found-mw (status 404))
(http-error forbidden-project (status 403))
(http-error insufficient-scope (status 403))
(http-error rate-limited (status 429))
(http-error invalid-cursor (status 400))

(qfn draft-visible ((r issue) (actor user-id) (show bool))           \\ Issue.php:436-439
  (or show (or (> r.status 0) (and (= r.status 0) (or (= r.created_by_user_id actor) (= r.reported_by actor))))))

(query issues-page (db tenant)
  (params (project project-id) (actor user-id) (show bool) (cur (option issues-cursor)) (lim page-limit))
  (body (keyset (where (from issue i) (and (= i.project_id project) (= i.state (enum row-state active))
                                           (draft-visible i actor show)))
                (order (nulls-low i.created) i.id) (cursor cur) (limit lim) (probe 1)))
              \\ L8.3 orders (created DESC, id DESC); the construct table has no direction row (G2S-LANGUAGE 7.4)
  (result (page issue-item)) (cardinality many))

(op list-issues
  (route get "/api/v3/project/{project_id}/issues" (constraint project_id "[0-9]+"))
  (pipeline (authenticate public-api (on-fail unauthorized))
            (permission project_id (on-missing not-found-mw) (on-forbidden forbidden-project) (via access-cache))
            (dry-run (header "X-FG-Dry-Run"))
            (rate-limit oauth-client (on-deny rate-limited))
            (scope "issues:read" (on-fail insufficient-scope)))
  (input (project_id project-id (in path))
         (cursor (option issues-cursor) (in query) (decode empty-to-null) (on-bad invalid-cursor))
         (limit page-limit (in query) (decode empty-to-null (default 50) (clamp 1 5000))))
  (body
    (let-port actor auth actor unit)
    (let-port show access has-permission (record (user actor) (perm "ISSUE_SHOW_DRAFT")))
    (read-page pg issues-page (project_id actor show cursor limit))
    (respond 200
      (record (data (map pg.rows (row r (record (id r.id) (uuid r.uuid) (issue_code r.name) (created_at r.created)))))
              (next_cursor pg.next) (prev_cursor pg.prev) (has_more pg.has_more) (limit limit))
      (headers (link (link-header pg.next pg.prev)))
      (serialize (created_at f2-iso-zulu)))))

(op probe-archive
  (route post "/probe/project/{pid}/issues/archive")
  (pipeline)
  (input (pid project-id (in path)) (code issue-code-text (in body)))
  (body
    (tx (update-present u issue (where (and (= project_id pid) (= state (enum row-state inactive))))
          (assign (name (some code)))
          (touch (state (enum row-state archived))))
        (swallow (as probe-orphan-archive) (catches throwable)
          (update-present v issue (where (and (= project_id pid) (is-null uuid)))
            (assign (state (enum row-state deleted))))))
    (respond 200 u.affected)))
