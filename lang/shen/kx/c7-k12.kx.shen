\\ The DSL-KERNEL K12 excerpt (C7 POST /api/v3/project/{project_id}/issues, as-is), closed so that
\\ the Shen typing leg can measure its inference count (G2S-03 acceptance: "the inference count of
\\ the completed C7 module is measured and recorded"). tcb-report class: out (test fixture).
\\ This is NOT the completed module: G2S-11 completes specs/c7-shaped.g2s.shen and re-measures.
\\ Closing stubs and deviations from the K12 text (each is recorded in the G2S-03 RECORD):
\\   S1 the v3-common names the excerpt elides are declared below with the M1a (columns ...)
\\      provision; every text type shares one collation (utf8mb4_unicode_ci) [stub]
\\   S2 the elided queries q-status-workflow, q-priority-list, q-issue-by-id, the lock seq-lock and the
\\      ports flags/clock/entropy are stubbed with the shapes K12 uses [stub]
\\   D1 (let actor (pipeline-actor)): no construct-table row for pipeline-actor -> a pre-tx port read
\\      (let-port actor auth actor unit) [KERNEL-GAP pipeline-actor]
\\   D2 (error field reason) inside collect-errors: Shen's reader rewrites the head `error`
\\      (simple-error) and the table has no row for it -> (fail validation (field F) (rule R))
\\      [KERNEL-GAP collect-errors error]
\\   D3 (from-instant now) for created/modified: no row -> the two columns are omitted
\\      [KERNEL-GAP from-instant]
\\   D4 (gt pseq (val r.proj_seq_num)) in n1: no row for val -> (true? (< r.proj_seq_num pseq))
\\      [KERNEL-GAP val]
\\   D5 (respond 201 (issue-response-v3 created) ...): the response builder is elided -> created.id
\\   D7 the legacy-hole ticket and bugs-md references are elided here (declarations; no Shen schema)
\\   D8 (decode-vocab pc issue-priority priority ...): priority is (option text255); the empty case
\\      is the codec rule's -> (get-or priority "") so the vocabulary label is a text [stub]
\\   S3 (G2S-11) every nullable column is refined to (option T): g2s-decl now enforces L4.2 under the
\\      M1a column provision (an unrefined nullable column is a typing rejection)
\\   D6 n6 (about (op c7-create-issue (deviation dev-4228-fix))) is typed against the base op; n7
\\      (about (ops ...)) is a trace shape and has no Shen typing (forms.shen types step/inductive)
(spec-module v3-issues-c7 (language g2s 1) (imports (v3-common (sha256 "<pinned>"))))

\\ ---- S1: v3-common stubs
(type project-id (newtype (int 32 signed (min 1))))
(type user-id (newtype (int 32 signed (min 1))))
(type issue-id (newtype (int 32 signed (min 1))))
(type issue-code (text (len 10 char) utf8mb4 utf8mb4_unicode_ci))
(type issue-name-text (text (len 127 char) utf8mb4 utf8mb4_unicode_ci))
(type text127 (text (len 127 char) utf8mb4 utf8mb4_unicode_ci))
(type text128 (text (len 128 char) utf8mb4 utf8mb4_unicode_ci))
(type text255 (text (len 255 char) utf8mb4 utf8mb4_unicode_ci))
(type text8191 (text (len 8191 char) utf8mb4 utf8mb4_unicode_ci))
(type lessons-label (text (len 255 char) utf8mb4 utf8mb4_unicode_ci))
(type uuid-text (text (len 36 char) utf8mb4 utf8mb4_unicode_ci))
(type bool01 (bool strict01))
(type permission-name (enum (storage int) (issue-show-draft 1)))
(type issue-status-code (int 8 signed))
(type issue-priority (int 8 signed))
(type ymd (date))
(http-error unauthorized (status 401))
(http-error not-found-mw (status 404))
(http-error not-found-ctl (status 404))
(http-error forbidden-project (status 403))
(http-error rate-limited (status 429))
(http-error insufficient-scope (status 403))
(http-error validation (status 422))
(http-error db-rejected (status 400))
(http-error lock-busy (status 422))
(http-error server-error (status 500))
(tenant-param has-issue-name-unique (bool))
(lock-decl seq-lock (key project-id))
(port flags (kind control-read) (sync sync)
  (op enabled (in (record (key text255) (project (option project-id)))) (out bool)) (phase pre-tx))
(port clock (kind control-read) (sync sync) (op now (in unit) (out instant)) (phase pre-tx))
(port entropy (kind control-read) (sync sync) (op uuid4 (in unit) (out uuid-text)) (phase pre-tx))
(port auth (kind control-read) (sync sync) (op actor (in unit) (out user-id)) (phase pre-tx))

(type seq-num  (int 32 signed))
(type proj-seq (int 32 signed))
(type row-state (enum (storage int) (active 1) (inactive 0) (deleted -1) (archived -2)
                      (imported -3) (service-user -4) (procore-user -6)))

(table issue (db tenant)
  (columns (id issue-id not-null) (project_id project-id not-null) (uuid uuid-text null)
           (name issue-name-text null) (seq_num (int 32 signed) not-null) (proj_seq_num (int 32 signed) null)
           (sort_code text127 null) (state (int 8 signed) not-null) (status issue-status-code null)
           (priority issue-priority not-null) (description text8191 null) (lessons_learned lessons-label null)
           (created_by_user_id user-id null) (reported_by user-id null) (reported_on ymd not-null))
  (refine (state row-state) (seq_num seq-num) (proj_seq_num (option proj-seq))
          (uuid (option uuid-text)) (name (option issue-name-text)) (sort_code (option text127))
          (status (option issue-status-code)) (description (option text8191))
          (lessons_learned (option lessons-label)) (created_by_user_id (option user-id))
          (reported_by (option user-id)))
  (context (project-key project_id)))
(table project (db tenant)
  (columns (id project-id not-null) (default_issue_status text128 not-null) (default_issue_code issue-code not-null)
           (show_issue_lessons_learned bool not-null))
  (refine (show_issue_lessons_learned bool01)))
(table issue_status (db tenant) (columns (project_id project-id not-null) (label text255 not-null) (code issue-status-code not-null)))

(legacy lr-11 issue (in state (lits 1 0 -1 -2 -3 -4 -6)) refuse
  (why "State.php:16-22; issue.state tinyint NOT NULL DEFAULT '0' admits other values"))
(legacy lr-09c project (like-param-refined default_issue_code) refuse
  (why "IssueRepository.php:1417 LIKE '%code%' with the code unescaped: % and _ in a code are wildcards"))

(port access (kind control-read) (sync sync)
  (op has-permission (in (record (user user-id) (perm permission-name))) (out bool))
  (phase pre-tx in-tx) (failure (propagate 500)) (memo per-request) (dry-run execute)
  (scope-key tenant) (model kv-with-ttl) (verify forall-valuations))
(port feature-config (kind control-read) (sync sync)
  (op issue-management-on (in project-id) (out bool)
      (codec (php-json-decode general-config (on-invalid no-keys)) (php-loose-eq 1)))
  (phase pre-tx) (failure (propagate 500)) (memo per-request) (dry-run execute)
  (scope-key project) (model kv-with-ttl) (verify forall-valuations))
(port issue-events (kind enqueue) (sync async)
  (op created (in (record (issue-id issue-id))) (out unit))
  (phase post-commit) (legacy-phase in-tx)
  (failure swallow) (requires-sweeper false)
  (idempotency none) (dry-run suppress) (scope-key (tenant project))
  (delivery best-effort) (domain (issue-id))
  (model scripted-fanout)
  (crash-points (enqueue-before-commit) (commit-after-enqueue))
  (verify forall-valuations))

(qfn draft-visible ((r issue) (actor user-id) (show bool))
  (or show (or (> r.status 0) (and (= r.status 0) (or (= r.created_by_user_id actor) (= r.reported_by actor))))))

(query q-project-c7 (db tenant) (params (p project-id))
  (body (select (where (from project pr) (= pr.id p))
                (default_issue_status pr.default_issue_status) (show_ll pr.show_issue_lessons_learned)))
  (result (record (default_issue_status text128 always) (show_ll bool always))) (cardinality zero-or-one))
(query q-project-code (db tenant) (params (p project-id))
  (body (select (where (from project pr) (= pr.id p)) (code pr.default_issue_code)))
  (result (record (code issue-code always))) (cardinality zero-or-one))
(query q-max-seq-visible (db tenant) (params (p project-id) (code issue-code) (actor user-id) (show bool))
  (body (group (where (from issue i) (and (= i.project_id p) (contains i.name code)
                                          (= i.state (enum row-state active)) (draft-visible i actor show)))
               (keys) (aggs (m (max i.seq_num)))))
  (result (record (m (option seq-num) nullable))) (cardinality one))
(query q-max-pseq-visible (db tenant) (params (p project-id) (actor user-id) (show bool))
  (body (group (where (from issue i) (and (= i.project_id p) (= i.state (enum row-state active)) (draft-visible i actor show)))
               (keys) (aggs (m (max i.proj_seq_num)))))
  (result (record (m (option proj-seq) nullable))) (cardinality one))
\\ S2: elided queries, stubbed
(query q-status-workflow (db tenant) (params (p project-id))
  (body (select (where (from issue_status s) (= s.project_id p)) (code s.code)))
  (result (record (code issue-status-code always))) (cardinality many))
(query q-priority-list (db tenant) (params (p project-id))
  (body (select (where (from issue_status s) (= s.project_id p)) (code s.code)))
  (result (record (code issue-priority always))) (cardinality many))
(query q-issue-by-id (db tenant) (params (id issue-id))
  (body (select (where (from issue i) (= i.id id)) (id i.id)))
  (result (record (id issue-id always))) (cardinality zero-or-one))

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

(defn next-seq
  {(option seq-num) --> i64}
  [none]   -> 1
  [some M] -> (add M 1))
(defn next-pseq
  {(option proj-seq) --> i64}
  [none]   -> 1
  [some M] -> (add M 1))

(formatter issue-name ((code issue-code) (seq i64)) issue-name-text
  (concat code "-" (pad-left-nontrunc (to-text seq) 3 "0")) (max-chars 31))
(formatter sort-code ((code issue-code) (seq i64)) text127
  (concat code "-" (pad-left-nontrunc (to-text seq) 4 "0")) (max-chars 31))

(syntax (c7-numbering Gate MaxSeqQ MaxPseqQ)
  (seq (when Gate (lock got seq-lock project_id) (unless (some-is got 1) (fail lock-busy)))
       (read-one code q-project-code (project_id) (or (fail server-error)))
       (read-one ms MaxSeqQ (project_id code.code actor show))
       (read-one mp MaxPseqQ (project_id actor show))
       (let seq  (next-seq ms.m))
       (let pseq (next-pseq mp.m))))

(op c7-create-issue
  (route post "/api/v3/project/{project_id}/issues" (constraint project_id "[0-9]+"))
  (pipeline (authenticate public-api (on-fail unauthorized))
            (permission project_id (on-missing not-found-mw) (on-forbidden forbidden-project) (via access-cache))
            (dry-run (header "X-FG-Dry-Run") (outer-tx))
            (rate-limit oauth-client (on-deny rate-limited))
            (scope "issues:write" (on-fail insufficient-scope))
            (audit api-write))
  (input (project_id project-id (in path))
         (description (option text8191) (in body) (decode empty-to-null))
         (status (option text255) (in body) (decode php-empty-to-null))
         (priority (option text255) (in body) (decode php-empty-to-null))
         (lessons_learned (option lessons-label) (in body) (decode empty-to-null)))
  (body
    (let-port actor auth actor unit)
    (read-one pr q-project-c7 (project_id) (or (fail not-found-ctl)))
    (let-port im feature-config issue-management-on project_id)
    (let-port show access has-permission (record (user actor) (perm (enum permission-name issue-show-draft))))
    (let-port fa flags enabled (record (key "multi-equipment-issues") (project (some project_id))))
    (let-port fb flags enabled (record (key "sdlcd-2889-renumber-observations") (project (some project_id))))
    (let-port now clock now unit)
    (let-port uid entropy uuid4 unit)
    (collect-errors v
      (check status
        (let label (get-or status pr.default_issue_status))
        (when (blank? label) (fail validation (field status) (rule required)))
        (decode-vocab st issue-status-code (trim label) (q-status-workflow project_id) (or (fail validation (field status) (rule not-supported)))))
      (check priority
        (decode-vocab pc issue-priority (get-or priority "") (q-priority-list project_id)
          (empty (default-codec priority-default-ladder))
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
          (emit issue-events created (record (issue-id ins.last-id)) (phase legacy-in-tx)))
        (read-one created q-issue-by-id (ins.last-id) (or (fail server-error)))
        (respond 201 created.id (serialize (reported_on f1-ymd) (created_at f2-iso-zulu)))))))

(legacy-snapshot c7-create-issue dry-run (why "the dry-run outer tx may take its read view before GET_LOCK (C4) [I]; nothing persists"))
(legacy-hole sdlcd-4228 (ticket tbd) (summary "number reused after soft-delete; unlocked MAX+1 race with flags off"))
(legacy-hole lh-nonactive (ticket tbd) (summary "an INACTIVE (column default), ARCHIVED, IMPORTED, SERVICE_USER or PROCORE_USER row holds the max"))
(legacy-hole lh-multi-error (ticket tbd) (summary "fallback only if OPEN 6 is rejected: fail-first decoding reports one field error where PHP reports all"))
(legacy-hole d-g03 (ticket tbd) (summary "another user's draft or a NULL-status row holds the max"))

(query q-max-seq-all (db tenant) (params (p project-id) (code issue-code) (actor user-id) (show bool))
  (body (group (where (from issue i) (and (= i.project_id p) (contains i.name code))) (keys) (aggs (m (max i.seq_num)))))
  (result (record (m (option seq-num) nullable))) (cardinality one))
(query q-max-pseq-all (db tenant) (params (p project-id) (actor user-id) (show bool))
  (body (group (where (from issue i) (= i.project_id p)) (keys) (aggs (m (max i.proj_seq_num)))))
  (result (record (m (option proj-seq) nullable))) (cardinality one))
(deviation dev-4228-fix (of c7-create-issue) (status proposed) (owner fg-f4)
  (replace (c7-numbering (or fa fb) q-max-seq-visible q-max-pseq-visible) (c7-numbering true q-max-seq-all q-max-pseq-all))
  (why "lock always; MAX over every row of the project in every state and status (pilot AX-LOCK, AX-SLOT)"))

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
(invariant n8-error-leaves-issue-unchanged (about (op c7-create-issue)) (shape step)
  (assume (not (responds 201)))
  (claim (= (rows issue post) (rows issue pre)))
  (expect pass))
(lemma l1-max-plus-one-fresh (twin n1-fresh-visible) (uses q-max-axioms))
