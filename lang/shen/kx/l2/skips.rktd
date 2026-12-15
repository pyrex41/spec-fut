;; The L2 cases with no DSL spelling (G2S-06′a, G2S-06′b; compiler/lang/g2s-kx.rkt --suite l2). tcb-report class: out.
;; compiler/lang/l2-diff.rkt prep lists every Q-IR case it cannot translate, with the reason; suite l2
;; requires that set to equal this list exactly, so a case can neither drop out of L2 silently nor stay
;; listed once it is translated. (CORPUS CASE "REASON"); the reason is documentation only.
;; Why each family is out: a desc order key has no spelling (the construct table has no direction row,
;; G2S-LANGUAGE §7.4 NG-3), which leaves out FG's own C5 order (created DESC, id DESC); fixpoint,
;; datalog and union-all have no construct-table row (the DSL has no recursive relation and no union);
;; a projection or distinct below the top has no spelling (select is outermost); the DSL left-join takes
;; one table on its right (K8); one DSL insert writes one (values ...) row (K8); (db-clock) and the
;; two-session cases (raw SQL, engine observations) are not DSL statements. lang/shen/kx/l2/tx-corpus.json
;; carries the three qtx update cases again with a literal touch.
(
 (qoracle account_activity_ids "union-all has no DSL spelling (no rel:union row)")
 (qoracle can_view_account "a datalog query (recursive rules) has no DSL spelling")
 (qcoll reach "fixpoint has no DSL spelling (the DSL has no recursive relation)")
 (qcoll reach_from "fixpoint has no DSL spelling (the DSL has no recursive relation)")
 (qcoll union_names "union-all has no DSL spelling (no rel:union row)")
 (qcoll distinct_name_bin "a distinct below the top has no DSL spelling")
 (qcoll contains_union "union-all has no DSL spelling (no rel:union row)")
 (qpage first_page "a desc order key has no spelling (no direction row, G2S-LANGUAGE §7.4 NG-3)")
 (qpage page_fwd "a desc order key has no spelling (no direction row, G2S-LANGUAGE §7.4 NG-3)")
 (qpage page_bwd "a desc order key has no spelling (no direction row, G2S-LANGUAGE §7.4 NG-3)")
 (qpage rank_mixed "a desc order key has no spelling (no direction row, G2S-LANGUAGE §7.4 NG-3)")
 (qpage by_name "a desc order key has no spelling (no direction row, G2S-LANGUAGE §7.4 NG-3)")
 (qpage all_desc_high "a desc order key has no spelling (no direction row, G2S-LANGUAGE §7.4 NG-3)")
 (qpagepg by_prio_desc "a desc order key has no spelling (no direction row, G2S-LANGUAGE §7.4 NG-3)")
 (qagg distinct_count "a distinct below the top has no DSL spelling")
 (qagg dup_sum "a projection below the top has no DSL spelling (select is outermost)")
 (qagg left_group_dep "a left-join whose right side is not a single table has no DSL spelling (K8)")
 (qagg left_nokeys_max "a left-join whose right side is not a single table has no DSL spelling (K8)")
 (qagg left_nullkey_max "a left-join whose right side is not a single table has no DSL spelling (K8)")
 (qstrict decimal_rounding "a multi-row insert has no DSL spelling (one (values ...) row, K8)")
 (qstrict null_keys "a multi-row insert has no DSL spelling (one (values ...) row, K8)")
 (qstrict multirow_atomic "a multi-row insert has no DSL spelling (one (values ...) row, K8)")
 (qstrict multirow_dup_within "a multi-row insert has no DSL spelling (one (values ...) row, K8)")
 (qtx patch_identical "(db-clock) has no DSL spelling (the clock is a port, G3 from-instant)")
 (qtx patch_dirty "(db-clock) has no DSL spelling (the clock is a port, G3 from-instant)")
 (qtx clock_per_statement "(db-clock) has no DSL spelling (the clock is a port, G3 from-instant)")
 (qtx read_lock_max_rc "a two-session case (raw SQL and engine observations) has no DSL spelling")
 (qtx read_lock_max_rr "a two-session case (raw SQL and engine observations) has no DSL spelling")
 (qtx c7_code_twice_rc "a two-session case (raw SQL and engine observations) has no DSL spelling")
 (qtx c7_code_twice_quiet "a two-session case (raw SQL and engine observations) has no DSL spelling")
 (qtx c7_code_twice_rr "a two-session case (raw SQL and engine observations) has no DSL spelling")
 (qtx c7_max_vs_desc_first "a two-session case (raw SQL and engine observations) has no DSL spelling")
 (qtx lr09c_like "a two-session case (raw SQL and engine observations) has no DSL spelling")
)
