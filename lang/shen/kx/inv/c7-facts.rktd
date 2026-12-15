;; G2S-08′ X1 schema facts the M1a column provision of specs/c7-shaped.g2s.shen cannot state (K4).
;; One entry per tenant-param that guards a unique index: (PARAM TABLE (COLUMNS ...)).
;; has-issue-name-unique: DSL-KERNEL K4 `(tenant-param has-issue-name-unique bool (probe (index-exists
;; tenant issue issue_project_name_unique)))`; the index is UNIQUE issue(project_id, name), compared
;; under name's collation key (n4's claim, IssueRepository; G2S-DAG G2S-08 n4/n5).
((has-issue-name-unique "issue" ("project_id" "name")))
