;; KX-full stage b-q (G2S-03b): twins comparing the Shen leg against q-rules (G2-20).
;; tcb-report class: out (test corpus). Run by compiler/lang/g2s-kx.rkt --suite q.
;;
;; The verdict oracle is q-rules' check-query-policy, run in-process at the fixed scope "admin" (no
;; context key, so no Z3 non-interference run): a case's Shen verdict (the prelude plus its DSL query,
;; typed by the pinned Shen through g2s-decl and the kernel, G2S-R1 mapping) must equal q-rules'
;; verdict on its Q-IR twin, PASS = accepted and REJECT = a q-rules diagnostic, in both directions.
;; ERROR or UNKNOWN on either side is red.
;; The role (pass | fail) is corpus integrity, not the verdict: a fail twin must be rejected by
;; q-rules at its site (the diagnostic's rule, and its reason matching the site's format string)
;; and by Shen in g2s.q.qx; a pass twin must be accepted by q-rules. A vacuous twin (a misspelt Q-IR
;; column "agreeing" with a Shen rejection at the schema-check rule) is therefore red.
;;
;; (prelude TEXT): the DSL declarations every case is typed under. The Q-IR schema is not written
;;   by hand: g2s-kx.rkt derives it from the prelude's type and table forms (int, newtype of int ->
;;   int; text -> text; bool -> bool; null -> not_null false; (db D) -> database D).
;; (cases (NAME pass SITE SHEN QIR PARAMS) | (NAME fail SITE SHEN-DEF SHEN QIR PARAMS) ...)
;;   SHEN    the query form (query qx ...), appended to the prelude
;;   QIR     its Q-IR twin; PARAMS the Q-IR parameter list. A DSL alias is dropped: a single scan
;;           reads bare column names; a join reads (col "l" C) / (col "r" C) in ON, and after it the
;;           right side's clashing names are renamed r_C (q-interp join-output-cols)
;; (neighbours (FAIL PASS) ...): every fail twin once, with a pass twin differing in the construct
;;   under test.
;; (known (NAME SHEN-VERDICT Q-VERDICT SHEN QIR PARAMS WHY) ...): recorded divergences, outside the
;;   twins and asserted exactly (Q-VERDICT is pass or the site id q-rules rejects at), so a change
;;   either way is seen. Reported for a ruling (wf3/G2S-03b-q/RECORD.md).
;; (dispositions (ID RULE FORMAT twin) | (ID RULE FORMAT no-schema WHY) ...): every rejection site on
;;   check-query-policy's typing path: q-rules.rkt's reject / raise-diagnostic calls and the
;;   (error 'q-core|'q-schema FORMAT ...) calls of the named q-core / q-interp / q-schema functions
;;   (FORMAT then carries the "q-core: " prefix of the message). The suite extracts the sites from the
;;   sources and requires this list to equal them exactly.
;;
;; Hand translation of the Q-IR twins is a common mode of this corpus until a DSL -> Q-IR
;; elaboration exists (dsl-read stops at the typed core, G2S-04b); the schema is derived.
((prelude "(type uid (newtype (int 32 signed (min 1))))
(type seqn (int 32 signed))
(type t255 (text (len 255 char) utf8mb4 utf8mb4_bin))
(type flag (bool tinyint01))
(table issue (db tenant)
  (columns (id uid not-null) (project_id uid not-null) (seq_num seqn not-null) (pseq seqn null)
           (code t255 not-null) (name t255 null) (done flag not-null))
  (refine (pseq (option seqn)) (name (option t255))))
(table tag (db tenant)
  (columns (id uid not-null) (issue_id uid null) (note t255 null))
  (refine (issue_id (option uid)) (note (option t255))))
(table client (db fg_config)
  (columns (id uid not-null) (label t255 not-null)))")
 (cases
  ;; Rule:No-Is-Null-On-Not-Null (A9, C18): derived nullability, base and left-join
  (isnull-nl-pass pass null-not-null
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (is-null i.pseq))) (result (record)) (cardinality many))"
   (filter (is-null "pseq") (scan "issue")) (("p" "int")))
  (isnull-nn-fail fail null-not-null g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (is-null i.code))) (result (record)) (cardinality many))"
   (filter (is-null "code") (scan "issue")) (("p" "int")))
  (notnull-nl-pass pass null-not-null
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (not-null i.name))) (result (record)) (cardinality many))"
   (filter (not-null "name") (scan "issue")) (("p" "int")))
  (notnull-nn-fail fail null-not-null g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (not-null i.seq_num))) (result (record)) (cardinality many))"
   (filter (not-null "seq_num") (scan "issue")) (("p" "int")))
  (antijoin-pass pass null-not-null
   "(query qx (db tenant) (params (p uid)) (body (where (left-join (from issue i) (from tag t) (= t.issue_id i.id)) (is-null t.id))) (result (record)) (cardinality many))"
   (filter (is-null "r_id") (left-join (scan "issue") (scan "tag") (= (col "r" "issue_id") (col "l" "id")))) (("p" "int")))
  (lj-preserved-fail fail null-not-null g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (left-join (from issue i) (from tag t) (= t.issue_id i.id)) (is-null i.id))) (result (record)) (cardinality many))"
   (filter (is-null "id") (left-join (scan "issue") (scan "tag") (= (col "r" "issue_id") (col "l" "id")))) (("p" "int")))
  ;; in ON the right side is its own table's row (q-rules types ON before the NULL extension)
  (lj-on-pass pass null-not-null
   "(query qx (db tenant) (params (p uid)) (body (left-join (from issue i) (from tag t) (and (= t.issue_id i.id) (is-null t.note)))) (result (record)) (cardinality many))"
   (left-join (scan "issue") (scan "tag") (and (= (col "r" "issue_id") (col "l" "id")) (is-null (col "r" "note")))) (("p" "int")))
  (lj-on-fail fail null-not-null g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (left-join (from issue i) (from tag t) (and (= t.issue_id i.id) (is-null t.id)))) (result (record)) (cardinality many))"
   (left-join (scan "issue") (scan "tag") (and (= (col "r" "issue_id") (col "l" "id")) (is-null (col "r" "id")))) (("p" "int")))
  (isnull-op-fail fail null-operand g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (is-null (= i.pseq i.seq_num)))) (result (record)) (cardinality many))"
   (filter (is-null (= "pseq" "seq_num")) (scan "issue")) (("p" "int")))
  ;; one database per query (K4; G2-27 single-database)
  (join-pass pass single-database
   "(query qx (db tenant) (params (p uid)) (body (join (from issue i) (from tag t) (= t.issue_id i.id))) (result (record)) (cardinality many))"
   (join (scan "issue") (scan "tag") (= (col "r" "issue_id") (col "l" "id"))) (("p" "int")))
  (db-fail fail single-database g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (join (from issue i) (from client c) (= c.id i.id))) (result (record)) (cardinality many))"
   (join (scan "issue") (scan "client") (= (col "r" "id") (col "l" "id"))) (("p" "int")))
  ;; predicate and expression typing (q-core infer-expr-type)
  (eq-pass pass eq-type
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (= i.id p))) (result (record)) (cardinality many))"
   (filter (= "id" (param "p" "int")) (scan "issue")) (("p" "int")))
  (eq-type-fail fail eq-type g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (= i.id i.code))) (result (record)) (cardinality many))"
   (filter (= "id" "code") (scan "issue")) (("p" "int")))
  (cmp-int-pass pass cmp-int
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (<= i.seq_num i.seq_num))) (result (record)) (cardinality many))"
   (filter (<= "seq_num" "seq_num") (scan "issue")) (("p" "int")))
  (cmp-bool-fail fail cmp-int g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (<= i.done i.done))) (result (record)) (cardinality many))"
   (filter (<= "done" "done") (scan "issue")) (("p" "int")))
  (not-pass pass not-bool
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (not (= i.id p)))) (result (record)) (cardinality many))"
   (filter (not (= "id" (param "p" "int"))) (scan "issue")) (("p" "int")))
  (not-bool-fail fail not-bool g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (not i.id))) (result (record)) (cardinality many))"
   (filter (not "id") (scan "issue")) (("p" "int")))
  (and-pass pass and-bool
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (and (= i.id p) i.done))) (result (record)) (cardinality many))"
   (filter (and (= "id" (param "p" "int")) "done") (scan "issue")) (("p" "int")))
  (and-bool-fail fail and-bool g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (and (= i.id p) i.seq_num))) (result (record)) (cardinality many))"
   (filter (and (= "id" (param "p" "int")) "seq_num") (scan "issue")) (("p" "int")))
  (in-pass pass in-list
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (in i.id p))) (result (record)) (cardinality many))"
   (filter (in "id" ((param "p" "int"))) (scan "issue")) (("p" "int")))
  (in-type-fail fail in-list g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (in i.code p))) (result (record)) (cardinality many))"
   (filter (in "code" ((param "p" "int"))) (scan "issue")) (("p" "int")))
  (where-bool-pass pass filter-bool
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) i.done)) (result (record)) (cardinality many))"
   (filter "done" (scan "issue")) (("p" "int")))
  (filter-bool-fail fail filter-bool g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) i.id)) (result (record)) (cardinality many))"
   (filter "id" (scan "issue")) (("p" "int")))
  (join-bool-fail fail join-bool g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (join (from issue i) (from tag t) t.id)) (result (record)) (cardinality many))"
   (join (scan "issue") (scan "tag") (col "r" "id")) (("p" "int")))
  ;; names: columns, tables, parameters
  (unk-col-fail fail unknown-column g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (= i.nosuch p))) (result (record)) (cardinality many))"
   (filter (= "nosuch" (param "p" "int")) (scan "issue")) (("p" "int")))
  (scan-pass pass unknown-table
   "(query qx (db tenant) (params (p uid)) (body (from issue i)) (result (record)) (cardinality many))"
   (scan "issue") (("p" "int")))
  (unk-table-fail fail unknown-table g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (from nosuch n)) (result (record)) (cardinality many))"
   (scan "nosuch") (("p" "int")))
  (unk-param-fail fail undeclared-param g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (= i.id zz))) (result (record)) (cardinality many))"
   (filter (= "id" (param "zz" "int")) (scan "issue")) (("p" "int")))
  (dup-param-fail fail dup-param g2s.q.qx
   "(query qx (db tenant) (params (p uid) (p uid)) (body (where (from issue i) (= i.id p))) (result (record)) (cardinality many))"
   (filter (= "id" (param "p" "int")) (scan "issue")) (("p" "int") ("p" "int")))
  ;; select (q-core project)
  (sel-pass pass project-dup
   "(query qx (db tenant) (params (p uid)) (body (select (from issue i) (a i.id) (b i.code))) (result (record)) (cardinality many))"
   (project ((as "id" "a") (as "code" "b")) (scan "issue")) (("p" "int")))
  (sel-dup-fail fail project-dup g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (select (from issue i) (a i.id) (a i.code))) (result (record)) (cardinality many))"
   (project ((as "id" "a") (as "code" "a")) (scan "issue")) (("p" "int")))
  (sel-empty-fail fail project-empty g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (select (from issue i))) (result (record)) (cardinality many))"
   (project () (scan "issue")) (("p" "int")))
  ;; group / sum (q-core group-sum)
  (sum-pass pass sum-int
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys i.code) (aggs (s (sum i.seq_num))))) (result (record)) (cardinality many))"
   (group-sum ("code") "seq_num" "s" (scan "issue")) (("p" "int")))
  (sum-text-fail fail sum-int g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys i.seq_num) (aggs (s (sum i.code))))) (result (record)) (cardinality many))"
   (group-sum ("seq_num") "code" "s" (scan "issue")) (("p" "int")))
  ;; G2-25': group with aggregates (q-core / q-interp group): the whole-table (keys) form and a
  ;; nullable sum, both Q-IR-narrower under group-sum (k-group-nokeys, k-sum-nullable), type here
  (agg-pass pass agg-int
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys) (aggs (n (count)) (c (count-col i.pseq)) (s (sum i.pseq)) (m (max i.seq_num))))) (result (record)) (cardinality one))"
   (group () () (("n" (count)) ("c" (count-col "pseq")) ("s" (sum "pseq")) ("m" (max "seq_num"))) (scan "issue")) (("p" "int")))
  (agg-keyed-pass pass agg-int
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys i.project_id) (aggs (m (min i.pseq))))) (result (record)) (cardinality many))"
   (group ("project_id") () (("m" (min "pseq"))) (scan "issue")) (("p" "int")))
  (agg-sum-text-fail fail agg-int g2s.q.qx
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys) (aggs (s (sum i.code))))) (result (record)) (cardinality one))"
   (group () () (("s" (sum "code"))) (scan "issue")) (("p" "int"))))
 (neighbours
  (isnull-nn-fail isnull-nl-pass) (notnull-nn-fail notnull-nl-pass) (lj-preserved-fail antijoin-pass)
  (lj-on-fail lj-on-pass) (isnull-op-fail isnull-nl-pass) (db-fail join-pass) (eq-type-fail eq-pass)
  (cmp-bool-fail cmp-int-pass) (not-bool-fail not-pass) (and-bool-fail and-pass) (in-type-fail in-pass)
  (filter-bool-fail where-bool-pass) (join-bool-fail join-pass) (unk-col-fail eq-pass) (unk-table-fail scan-pass)
  (unk-param-fail eq-pass) (dup-param-fail eq-pass) (sel-dup-fail sel-pass) (sel-empty-fail sel-pass)
  (sum-text-fail sum-pass) (agg-sum-text-fail agg-pass))
 (known
  (k-agg-max-text pass agg-int
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys) (aggs (m (max i.code))))) (result (record)) (cardinality one))"
   (group () () (("m" (max "code"))) (scan "issue")) (("p" "int"))
   "the DSL orders text (ordable) for min/max; Q-IR's group takes min/max over int (and enum, rejected by enum-agg-order) only: a collated text MAX needs a key-class representative PG would have to render (G2-25'). Q-IR narrower")
  ;; Q-IR is narrower than the DSL here (the Racket judgment has no schema for the construct yet)
  (k-text-order pass cmp-int
   "(query qx (db tenant) (params (p uid)) (body (where (from issue i) (< i.code i.code))) (result (record)) (cardinality many))"
   (filter (< "code" "code") (scan "issue")) (("p" "int"))
   "Q-IR orders int only; the DSL orders text within one collation (q-coll, G2-22a/G2-24). Q-IR narrower")
  (k-sum-nullable pass sum-int
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys i.code) (aggs (s (sum i.pseq))))) (result (record)) (cardinality many))"
   (group-sum ("code") "pseq" "s" (scan "issue")) (("p" "int"))
   "Q-IR group-sum needs an int NOT NULL column; SQL SUM over a nullable column is defined (NULL-skipping). Q-IR narrower (aggregates, G2-25)")
  (k-group-nokeys pass group-keys
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys) (aggs (s (sum i.seq_num))))) (result (record)) (cardinality one))"
   (group-sum () "seq_num" "s" (scan "issue")) (("p" "int"))
   "Q-IR group-sum needs a key; the DSL's whole-table aggregate (keys) is used by c7-shaped's MAX queries. Q-IR narrower (G2-25)")
  (k-group-dupkeys pass group-dupkeys
   "(query qx (db tenant) (params (p uid)) (body (group (from issue i) (keys i.code i.code) (aggs (s (sum i.seq_num))))) (result (record)) (cardinality many))"
   (group-sum ("code" "code") "seq_num" "s" (scan "issue")) (("p" "int"))
   "GROUP BY a, a is legal SQL; q-core refuses a repeated key name. Q-IR narrower (G2-25)")
  ;; the DSL is stricter: a query declares its database, Q-IR has none
  (k-db-declared reject pass
   "(query qx (db tenant) (params (p uid)) (body (from client c)) (result (record)) (cardinality many))"
   (scan "client") (("p" "int"))
   "Shen types a (db tenant) query's tables at tenant; a Q-IR query carries no declared database, so a lone fg_config scan passes single-database. The declared db belongs to dsl-read's elaboration (G2S-04b) or q-compiler"))
 (dispositions
  (single-database "single-database" "query touches more than one database: ~a" twin)
  (zero-date "no-zero-date-literal" "zero-date literal ~s (MySQL 1525 under S0)" no-schema "Q-IR reads a string as a column name and has no date literal; the Shen leg types a text literal against a date column as a type error whatever its value (QM-27)")
  (null-operand "no-is-null-on-not-null" "is-null / not-null operand must be a column: ~s" twin)
  (null-not-null "no-is-null-on-not-null" "is-null / not-null on NOT NULL column ~a (derived nullability)" twin)
  (coll-two-explicit "coll-explicit" "two explicit collations ~a in one comparison" no-schema "G2-22b': the q twins' prelude declares no collation (q-schema-of builds plain columns); the DSL's (collate e c) is the only way to mix collations (DSL-KERNEL K7) and Shen types two collations as a type error; the Q-IR judgment is pinned by QM-11p in q-rules")
  (coll-implicit "coll-explicit" "collations ~a compared without an explicit collate" no-schema "G2-22b': the q twins' prelude declares no collation; Shen types text at one collation per comparison (DSL-KERNEL K7); pinned by QM-11p in q-rules")
  (opaque-store "opaque-store" "opaque_store column ~a is compared or deduped" no-schema "G2-22b': opaque_store is a storage class of q-schema, not a Shen type (labels.rktd QM-30); pinned by QM-30 in q-rules")
  (ascii-required "ascii-required" "column ~a is compared or deduped under an `ascii` collation without the ascii domain" no-schema "G2-22b': text domains are a q-schema column attribute the q twins' prelude does not declare (labels.rktd QM-31); pinned by QM-31 in q-rules")
  (coll-fixpoint-step "coll-fixpoint-step" "collated column ~a compared under ~a inside a fixpoint step" no-schema "G2-22b': the q twins' prelude declares no collation, so no q twin has a collated column to view under another collation; pinned by the coll-fixpoint-step cases in q-rules")
  (like-param "like-param-refined" "contains pattern ~s is not a parameter with the LR-09 refinement (like-param-refined)" no-schema "G2-26': a Q-IR parameter carries LR-09 in its object form (refine); the DSL types the pattern by its refined type (issue-code, legacy lr-09c); pinned by QM-34 in q-rules")
  (contains-text "schema-check" "q-core: contains expects collated text operands: ~s" no-schema "G2-26': the q twins' prelude declares no collation, so no q twin can type a contains; the DSL's contains is typed by the kernel (terms.shen [contains E P], DSL-KERNEL K7)")
  (collate-text "schema-check" "q-core: collate expects a text operand: ~s" no-schema "G2-22b': Q-IR's (collate e c) on a non-text operand; the DSL's collate is typed (expr (text C) N) by the kernel (DSL-KERNEL K7)")
  (int-slash "no-int-slash" "integer `/` in a query: ~s (Q-IR has no `/`)" no-schema "the DSL bans div (g2s-table table-banned), so a DSL query has no integer `/`; the Q-IR judgment is pinned by QM-29 in q-rules (G2-21'), and PG would truncate where MySQL returns a decimal")
  (scope "scope" "unknown query scope: ~s" no-schema "a DSL query has no scope: the scope and context key are Q-IR policy inputs (G2-27); this suite runs at the fixed scope admin")
  (pii "no-pii-leak" "query in ~a scope leaks PII column(s): ~a" no-schema "the DSL has no pii column tag; Shen types no scope")
  (params-shape "schema-check" "q-core: params must be a list of [name, type] pairs" no-schema "Q-IR parameter list shape; a DSL params clause is a list by construction")
  (param-ident "schema-check" "q-core: invalid parameter name: ~s" no-schema "identifier spelling: the DSL kebab->snake map is dsl-read's (G2S-04b)")
  (param-noname "schema-check" "q-core: param object missing name" no-schema "Q-IR JSON parameter object shape")
  (param-notype "schema-check" "q-core: param ~a missing type" no-schema "Q-IR JSON parameter object shape; a DSL param always carries its type")
  (param-decl "schema-check" "q-core: invalid parameter declaration: ~s" no-schema "Q-IR parameter shape")
  (dup-param "schema-check" "q-core: duplicate parameter name in ~s" twin)
  (undeclared-param "schema-check" "q-core: undeclared bind parameter: ~a" twin)
  (int-range "schema-check" "q-core: integer literal out of 64-bit range: ~a" no-schema "a literal beyond +-(2^61-1) is a lint ban and has no Shen guard (UNKNOWN by design, G2S-R1)")
  (param-type "schema-check" "q-core: param ~a has type ~a, declared as ~a" no-schema "a DSL parameter is typed once, in params; Q-IR repeats the type at each use")
  (not-bool "schema-check" "q-core: not expects bool operand: ~s" twin)
  (and-bool "schema-check" "q-core: boolean operator expects bool operands: ~s" twin)
  (eq-type "schema-check" "q-core: equality type mismatch (~a vs ~a) in ~s" twin)
  (cmp-int "schema-check" "q-core: comparison operator expects int operands: ~s" twin)
  (in-list "schema-check" "q-core: in expects a non-empty list of ~a literals, params or null: ~s" twin)
  (scan-shape "schema-check" "q-core: scan expects table name string: ~s" no-schema "Q-IR AST shape; a DSL from names a table symbol")
  (filter-bool "schema-check" "q-core: filter predicate must be bool: ~s" twin)
  (project-empty "schema-check" "q-core: project requires non-empty column list: ~s" twin)
  (project-dup "schema-check" "q-core: duplicate projected column names: ~s" twin)
  (join-bool "schema-check" "q-core: join predicate must be bool: ~s" twin)
  (group-keys "schema-check" "q-core: group-sum requires non-empty list of key column names: ~s" no-schema "the DSL admits (keys) with no key; Q-IR narrower, known divergence k-group-nokeys")
  (group-shape "schema-check" "q-core: invalid group-sum sum-col/alias: ~s" no-schema "Q-IR names: the DSL aggregate is (name (sum E)) over an expression")
  (group-dupkeys "schema-check" "q-core: duplicate group-sum key columns: ~s" no-schema "GROUP BY a repeated key is legal SQL and the DSL admits it; Q-IR narrower, known divergence k-group-dupkeys")
  (group-alias "schema-check" "q-core: group-sum alias ~a collides with key columns" no-schema "Q-IR output naming: DSL keys are expressions, not output names")
  (sum-int "schema-check" "q-core: group-sum sum column ~a must have type int and be NOT NULL" twin)
  (union-arity "schema-check" "q-core: union-all arity mismatch (~a vs ~a)" no-schema "the DSL has no union-all form (DSL-KERNEL K8)")
  (union-type "schema-check" "q-core: union-all column type mismatch (~a vs ~a)" no-schema "the DSL has no union-all form (DSL-KERNEL K8)")
  (fix-name "schema-check" "q-core: invalid fixpoint CTE name: ~s" no-schema "the DSL has no fixpoint form (DSL-KERNEL K8)")
  (fix-shadow "schema-check" "q-core: fixpoint name ~a shadows existing relation" no-schema "the DSL has no fixpoint form (DSL-KERNEL K8)")
  (fix-group "schema-check" "q-core: fixpoint step cannot contain non-monotone group-sum" no-schema "the DSL has no fixpoint form (DSL-KERNEL K8)")
  (fd-group "fd-group" "group column ~a is neither a key, an aggregate nor determined by the keys ~a" no-schema "G2-25': the DSL group has keys and aggregates only (DSL-KERNEL: fd-group is Racket-only), so a dependent column has no DSL form; pinned by QM-24 in q-rules")
  (enum-agg "enum-agg-order" "~a over the enum column ~a (MySQL compares an enum aggregate by label, ORDER BY by index)" no-schema "G2-25': the q twins' prelude derives no enum (q-type); the Shen ban on min/max over mysql-enum is labels.rktd QM-36 (kx cases qm36-fail / qm36-pass); pinned by QM-36 in q-rules")
  (agg-shape "schema-check" "q-core: group expects key and dependent column names and aggregates (alias (count) | (count-col|sum|min|max col)): ~s" no-schema "G2-25': Q-IR AST shape; the DSL's aggs clause is typed by the kernel (terms.shen aggs)")
  (agg-int "schema-check" "q-core: aggregate ~a expects an int column (min/max: or an enum): ~s" twin)
  (agg-dup "schema-check" "q-core: duplicate group output column names: ~s" no-schema "G2-25': Q-IR output naming: DSL keys are expressions, not output names")
  (group-concat "schema-check" "q-core: group-concat is unsupported (aggregate as a JSON array, or in the app): ~s" no-schema "G2-25' (G2-DAG-PG row G2-25', E-13): GROUP_CONCAT is dropped; the DSL's group-concat is later (g2s-constructs) and has no kernel rule")
  (offset-literal "no-offset-literal" "datetime literal with a UTC offset ~s" no-schema "G2-24': Q-IR reads a string as a column name and has no datetime literal; the Shen leg has no offset literal (DSL-KERNEL static bans); pinned by QM-26 in q-rules")
  (keyset-lemma "keyset-lemma" "the rendered successor predicate differs from the keyset meaning: ~a" no-schema "G2-24': a property of q-render's lowering, not of a query; every admitted shape is proved in the q-rules unit (arity 1-3), and QM-20a-d make it fire")
  (order-top "order-top" "order-by, limit and keyset stand only at the top of a query" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only")
  (order-key-type "order-key-type" "order key ~a has type ~a" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only")
  (order-key-domain "order-key-domain" "order key ~a under ~a needs no_ctl (ascii_alnum under an ascii collation)" no-schema "G2-24': text domains and collations are q-schema attributes the q twins' prelude does not declare")
  (keyset-key-type "keyset-total" "keyset key ~a must be an int or a collated text" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only")
  (keyset-null-lead "keyset-total" "nullable keyset key ~a is not the leading key" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only")
  (keyset-nulls "keyset-total" "nullable keyset key ~a has no nulls_low / nulls_high" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only; pinned by QM-13 in q-rules")
  (order-empty "schema-check" "q-core: order-by needs at least one key: ~s" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only")
  (limit-arg "schema-check" "q-core: limit expects an int >= 0 or an int param: ~s" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only")
  (keyset-shape "schema-check" "q-core: keyset needs one cursor param per key and probe 0 or 1: ~s" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only")
  (keyset-cursor "schema-check" "q-core: keyset cursor ~s must be a param of its key's type ~a" no-schema "G2-24': order totality and the keyset lemma stay Racket-only (G2S-LANGUAGE K8, M1b); the q twins' Shen leg types an order's shape only")
  (fix-type "schema-check" "q-core: fixpoint step column type mismatch (~a vs ~a)" no-schema "the DSL has no fixpoint form (DSL-KERNEL K8)")
  (fix-arity "schema-check" "q-core: fixpoint step arity mismatch (~a vs ~a)" no-schema "the DSL has no fixpoint form (DSL-KERNEL K8)")
  (unknown-op "schema-check" "q-core: unknown relational operator: ~s" no-schema "Q-IR operator set; the DSL's relational forms are closed (lint, G2S-02); exists/keyset/min/max/count have no Q-IR form yet")
  (ctx-param "rule" "~a-scoped query must declare ~a bind parameter ~a" no-schema "context isolation (G2-27) is a Q-sym non-interference proof over a declared context key; the DSL query has no scope")
  (ctx-ni "rule" "query violates semantic ~a non-interference" no-schema "semantic non-interference (Rosette/Z3, QM-17): no typing schema can carry it")
  (concrete-ast "schema-check" "q-core: expected a concrete query AST" no-schema "Q-IR AST shape (symbolic terms)")
  (unknown-column "schema-check" "q-core: unknown column: ~a" twin)
  (col-ref "schema-check" "q-core: invalid column ref: ~s" no-schema "Q-IR reference shape; a DSL reference is alias.column")
  (join-side "schema-check" "q-core: invalid join side in column ref: ~s" no-schema "Q-IR l/r side spelling; DSL references are alias-qualified")
  (join-ambiguous "schema-check" "q-core: ambiguous column ~a in join predicate; qualify with l.~a or r.~a" no-schema "DSL references are always alias-qualified, so never ambiguous")
  (join-unknown "schema-check" "q-core: unknown column ~a in join predicate" no-schema "unqualified Q-IR join references only; a DSL alias.column is (col side C), twinned at unknown-column")
  (join-ref "schema-check" "q-core: invalid join column ref: ~s" no-schema "Q-IR reference shape")
  (project-alias "schema-check" "q-core: invalid project alias: ~s" no-schema "identifier spelling of a Q-IR alias (dsl-read's map, G2S-04b)")
  (project-item "schema-check" "q-core: invalid project item: ~s" no-schema "Q-IR project item shape; a DSL select field is (name expr)")
  (q-type "schema-check" "q-schema: invalid column/parameter type: ~s" no-schema "Q-IR has three types (int, bool, text); a DSL type outside them (date, enum over text, option) has no Q-IR twin until Q-IR widens")
  (unknown-table "schema-check" "q-schema: unknown table: ~a" twin)))
