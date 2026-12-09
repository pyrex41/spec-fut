# Queries & Datalog (`Q-IR`)

`compiler/q-core.rkt` is a Cosette-style relational algebra and stratified Datalog kernel with **exact SQL bag semantics (K-relations)**. Given a schema catalog (`specs/q-schema.json`) and a query bundle (`specs/queries.json`), it proves query-rewrite equivalence, enforces semantic tenant non-interference and PII taint rules, compiles stratified Datalog to `WITH RECURSIVE`, and emits parameterized SQL for **PostgreSQL** (`$1, $2, ...`) and **SQLite** (`?1, ?2, ...`).

## One interpreter, two domains

The meaning of a Q-IR query is `compiler/q-interp.rkt`, the only Q-IR evaluator. It is written once against a value domain and run under two (`compiler/q-dom.rkt`): **Q-sym** (Rosette terms) for the bag-equivalence and tenant non-interference proofs in `q-core.rkt`, and **Q-conc** (concrete values) for the reference evaluator of the SQL differentials (`checks/q-oracle.rkt`). q-interp is **parametric in (fixpoint, key_c, le_c, contains_c, dedupe)**, and Q-sym and Q-conc instantiate those five parameters and differ nowhere else:

| Parameter | Q-sym | Q-conc |
| --- | --- | --- |
| `fixpoint` | unrolled to depth `D = 3` (bounded) | set union iterated to convergence |
| `key_c` | integer `=` on the encoding (text is an integer), `<=>` on bool | exact `equal?` on host values (text is a string) |
| `le_c` | integer `<=` | integer `<=` |
| `contains_c` | no operator yet (restricted `contains`, G2-26) | no operator yet |
| `dedupe` | every row kept, multiplicity 1 for the first live occurrence and 0 after | first live occurrence kept, the rest dropped |

`checks/check-q-single-semantics.sh` (run first by the `query` check) fails if a second Q-IR evaluator reappears under `compiler/` or `checks/`, and `checks/check-q-mutants.sh` (the `q-mutants` check) shows that an `AND`-as-`OR` mutant in q-interp is killed in both domains.

## Quick run

Compile and verify the default query suite:

```sh
racket compiler/q-compiler.rkt --json specs/q-schema.json specs/queries.json /tmp/q-out
```

```json
{"ok":true}
```

`/tmp/q-out/` now contains `schema.pg.sql`, `schema.sqlite.sql`, `queries.pg.sql`, `queries.sqlite.sql`, and `queries.manifest.json`. Zero runtime values are ever interpolated into generated SQL: identifiers are validated against `specs/q-schema.json`, and every query parameter compiles to a strict positional placeholder.

## Schema catalog (`specs/q-schema.json`)

Every column is **`NOT NULL`** by default (enforcing 2-valued SQL logic without three-valued `NULL` surprises), typed as `int`, `bool`, or `text`, and optionally annotated with `CHECK` constraints and security tags (`tenant-key`, `pii`):

| Table | Columns | Constraints & security tags |
| --- | --- | --- |
| `accounts` | `id`, `tenant_id`, `balance`, `frozen`, `owner_email` | `tenant_id [tenant-key]`, `balance >= 0`, `frozen in 0..1`, `owner_email [pii]` |
| `transfers` | `id`, `tenant_id`, `from_acct`, `to_acct`, `amount` | `tenant_id [tenant-key]`, `amount > 0` |
| `org_edges` | `tenant_id`, `parent_org`, `child_org` | `tenant_id [tenant-key]` |
| `org_members` | `tenant_id`, `user_id`, `org_id` | `tenant_id [tenant-key]` |
| `org_accounts` | `tenant_id`, `org_id`, `acct_id` | `tenant_id [tenant-key]` |

`compiler/q-schema.rkt` compiles this catalog into matching DDL for PostgreSQL and SQLite with `NOT NULL` and `CHECK` clauses derived directly from the schema.

## Relational operators (K-relation semantics)

Every table is modeled as a finite bag mapping tuples to non-negative integer multiplicities (`K-relation`, bounded to `M = 3` symbolic rows per base table for non-recursive proofs and `M = 2` for fixpoint proofs).

| Operator | Syntax | Bag semantics |
| --- | --- | --- |
| `scan` | `["scan", "accounts"]` | Base table K-relation |
| `filter` | `["filter", pred, rel]` | Keeps tuple multiplicity if `pred` holds, else `0` |
| `project` | `["project", cols, rel]` | Sums multiplicities of tuples that project to the same output row |
| `join` | `["join", left, right, on]` | Multiplies multiplicities `m(l) * m(r)` for matching pairs |
| `union-all` | `["union-all", a, b]` | Adds multiplicities `m(a) + m(b)` |
| `distinct` | `["distinct", rel]` | Clamps any multiplicity `> 0` to `1` |
| `group-sum` | `["group-sum", keys, sum-col, as, rel]` | Groups by `keys`, weighted sum `sum(val * mult)`, SQL empty-group behavior |
| `exists` | `["exists", rel]` | Boolean predicate true iff total multiplicity `> 0` |

## Cosette optimization equivalence (`verify-q-equiv`)

A query entry in `specs/queries.json` may supply both a readable `spec` and an optimized `opt` plan (such as filter splitting or join reordering). `q-core.rkt` proves `eval(spec, DB) == eval(opt, DB)` as bags for every symbolic database up to bound `M = 3` and every valid parameter assignment.

If an optimization is unsound—for example, dropping `distinct` from a join rewrite—`verify-q-equiv` returns a concrete counterexample database with row multiplicities:

```json
{
  "ok": false,
  "stage": "query-equiv",
  "rule": "q-equiv",
  "transition": "outgoing_transfers_for_active",
  "reason": "optimized query is not bag-equivalent to spec",
  "model": {
    "params": { "tenant_id": 1 },
    "tables": {
      "accounts": [{ "id": 1, "tenant_id": 1, "balance": 10, "frozen": 0, "_mult": 2 }],
      "transfers": [{ "id": 5, "tenant_id": 1, "from_acct": 1, "to_acct": 2, "amount": 4, "_mult": 1 }]
    }
  }
}
```

## Semantic tenant isolation (`Rule:Tenant-Isolation`)

Syntactic checks ("does the AST mention `tenant_id`?") are easy to fool with an `OR` bypass or an unfiltered join partner. Instead, `compiler/q-rules.rkt` enforces **semantic non-interference** for every `"scope": "tenant"` query:

1. Construct two symbolic databases `DB_1` and `DB_2` that are **identical** on all rows where `tenant_id = $tenant_id`, while all other tenants' rows are completely arbitrary.
2. Ask Z3 to prove `eval(Q, DB_1, params) == eval(Q, DB_2, params)` as bags.

Any missing tenant filter, `OR` bypass, unfiltered join, or cross-tenant aggregate fails with `"stage": "query-sequent"`, `"rule": "tenant-isolation"`, and a concrete counterexample naming `leaking_tables`:

```json
{
  "ok": false,
  "stage": "query-sequent",
  "rule": "tenant-isolation",
  "transition": "list_unfrozen_accounts",
  "reason": "tenant-scoped query depends on other tenants' rows",
  "model": {
    "tenant_id": 1,
    "leaking_tables": ["accounts"]
  }
}
```

## PII tainting (`Rule:No-PII-Leak`)

Query scopes must be one of `tenant`, `public`, `analytics`, or `admin`. In `public` and `analytics` scopes, `Rule:No-PII-Leak` tracks column provenance through projections and aliases (`["as", "owner_email", "contact"]`) and rejects any query whose output retains a `pii`-tagged column:

```json
{
  "ok": false,
  "stage": "query-sequent",
  "rule": "no-pii-leak",
  "reason": "query in public scope leaks PII column(s): (contact)",
  "model": { "scope": "public", "pii_columns": ["contact"] }
}
```

## Stratified Datalog RBAC (`compiler/q-datalog.rkt`)

Recursive authorization rules (such as transitive org membership over `org_edges`, `org_members`, and `org_accounts`) are written as stratified Datalog in `specs/queries.json`:

1. **Stratification check:** `q-datalog.rkt` builds the predicate dependency graph and runs Bellman-Ford to reject any negative cycle (unstratifiable recursion) with `"stage": "datalog"`.
2. **Bounded fixpoint verification:** Each stratum is evaluated up to depth `D = 3` inside `q-core.rkt` so `Rule:Tenant-Isolation` and `Rule:No-PII-Leak` apply identically to recursive RBAC queries.
3. **SQL codegen:** `q-core.rkt` renders stratified rules as `WITH RECURSIVE ... UNION ...` CTEs compatible with both PostgreSQL and SQLite.

```sql
-- Example PostgreSQL emission for reachable_accounts (tenant-scoped RBAC)
WITH RECURSIVE
  user_org(tenant_id, user_id, org_id) AS (
    SELECT m.tenant_id, m.user_id, m.org_id
    FROM org_members AS m
    WHERE m.tenant_id = $1 AND m.user_id = $2
    UNION
    SELECT u.tenant_id, u.user_id, e.child_org
    FROM user_org AS u
    JOIN org_edges AS e
      ON u.tenant_id = e.tenant_id AND u.org_id = e.parent_org
  )
SELECT DISTINCT oa.acct_id
FROM user_org AS u
JOIN org_accounts AS oa
  ON u.tenant_id = oa.tenant_id AND u.org_id = oa.org_id
WHERE oa.tenant_id = $1;
```

## Offline 3-way differential qualification

Every generated SQL query is executed against randomized multi-tenant datasets in three independent engines and compared for **exact bag equality**:

| Engine | Runner | Check script |
| --- | --- | --- |
| `q-interp` under Q-conc (reference evaluator) | `checks/q-oracle.rkt` | `checks/check-query.sh`, `checks/check-postgres.sh` |
| SQLite (C API, `sqlite3_bind_*`) | `checks/q_sqlite_runner.c` | `checks/check-query.sh`, `checks/check-postgres.sh` |
| Ephemeral offline PostgreSQL (`PQexecParams`) | `checks/q_pg_runner.c` | `checks/check-postgres.sh` |

`checks/check-postgres.sh` boots a throwaway `initdb` + `pg_ctl` instance over a short Unix domain socket inside `$TMPDIR` (`listen_addresses=''`, zero TCP, zero network), loads the generated DDL, runs every parameterized query via `PQexecParams`, and asserts 100% bag agreement across PostgreSQL, SQLite, and `q-interp` under Q-conc.
