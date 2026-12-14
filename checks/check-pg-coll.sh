#!/bin/sh
# Collation on PostgreSQL (G2-22b′; G2-DAG-PG row G2-22b′): the collation legs of the `postgres` check.
#
#   sh checks/check-pg-coll.sh Q-PG-RUNNER WORK-DIR
#
# Called by checks/check-postgres.sh from the source root, with PGHOST/PGPORT, the S0-pg session
# (PGOPTIONS) and S0_PG_CHECK exported. Each leg runs checks/pg-coll-diff.rkt (untrusted) in its own
# fresh database:
#   base   every leg on the unmutated tree: the TOTAL cross-check of the generated fg_key_<c>
#          functions (compiler/coll-pg.rkt, checked) against q-coll coll-key for all six collations
#          over every code point PG text can hold in U+0001..U+FFFF and every corpus string, fail
#          closed exactly where q-coll is; ordering agreement with coll-compare on no_ctl strings;
#          the collation corpus checks/qcoll Q-conc == PostgreSQL, raw; the dup-key cases (23505 on the
#          primary key over <col>__k exactly when q-interp's key_c says the keys are equal).
#   mutants (each in a scratch copy, patch -F0, exactly its one target file):
#     CP-1   one perturbed entry in the generated function -> the total cross-check is red at U+00E9;
#     QM-03  the PAD axiom dropped in q-coll -> the corpus (name_eq) and the UNIQUE dup cases are red;
#     QM-05  citext rendered for every key -> the corpus (name_eq) is red;
#     QM-44  the fixpoint deduped by raw equality -> the recursive corpus case (reach) is red;
#     CP-3   q-interp's class-rep disabled (a dedupe shows its first row, the SQL the code point
#            minimum) -> the corpus case group_name_bin is red;
#     QM-16b (G2-26′) `contains` lowered as a substring over the concatenated 2-byte weights -> the
#            boundary-straddling row (weights 4100 4100 contain 0041 at byte offset 1) turns the corpus
#            case contains_name code=A red.
# G2-26′: the corpus's `contains` cases (table issues) are Q-conc == PostgreSQL like the rest: general_ci
# folding, no pad, contains(NULL,p) = U (not_contains_name), the stored __k and the fg_key_<c>(x) paths.
# Exit 0 when the base is green and every mutant is killed with its signature; 1 otherwise.
set -eu
QPG=$1
D=$2
SRC=$(pwd)
mkdir -p "$D"
# Rosette and the tree's modules are compiled once per tree, outside the source (as check-q-mutants.sh).
export PLTCOMPILEDROOTS="$D/zo:"
raco make checks/pg-coll-diff.rkt

fail() { echo "FAIL postgres (collation): $*" >&2; exit 1; }

coll_leg() { # ROOT DB OUT [LEG ...] -> the harness's exit code (2 for a setup failure here)
  root=$1 db=$2 o=$3
  shift 3
  psql -X -q -v ON_ERROR_STOP=1 -d postgres -c "CREATE DATABASE $db;" || return 2
  if [ "$db" = coll_qm05 ]; then
    # QM-05 renders citext; the extension exists, so the mutant dies on semantics, not on a load error
    psql -X -q -v ON_ERROR_STOP=1 -d "$db" -c "CREATE EXTENSION citext;" || return 2
  fi
  (cd "$root" && racket checks/pg-coll-diff.rkt checks/qcoll/schema.json checks/qcoll/queries.json \
     checks/qcoll/corpus.json "$o" "$db" "$QPG" "$@")
}

t0=$(date +%s)
rc=0
coll_leg "$SRC" coll "$D/base" > "$D/base.out" 2>&1 || rc=$?
cat "$D/base.out"
[ $rc -eq 0 ] || fail "collation legs on the unmutated tree (rc=$rc)"
[ "$(grep -c '^total: .* code points with a key, ' "$D/base.out")" = 6 ] || fail "the total cross-check did not cover the six collations"
grep -q '^total: utf8mb3_general_ci: 63487 code points with a key, 0 fail closed (of 63487)' "$D/base.out" ||
  fail "general_ci: not every one of the 63,487 representable BMP code points was checked"
[ "$(grep -c '^order: .* 0 adjacent pairs out of coll-compare order$' "$D/base.out")" = 6 ] || fail "ordering not checked for the six collations"
grep -q '^corpus: 73 cases compared raw$' "$D/base.out" || fail "the collation corpus did not run its 73 cases raw"
grep -q '^dup: 5 cases (3 expect 23505), primary keys on the key column$' "$D/base.out" || fail "the dup-key cases did not run"
echo "PASS collation legs: total cross-check, no_ctl ordering, corpus Q-conc == PostgreSQL, dup-key on __k ($(( $(date +%s) - t0 )) s)"

mutant() { # ID LEG ... ; leaves the harness output in $D/ID.out; returns 0 when the harness found a mismatch
  id=$1
  shift
  M="$D/$id"
  rm -rf "$M"
  mkdir -p "$M"
  cp -R compiler checks specs "$M/"
  chmod -R u+w "$M"
  target=$(sed -n 's|^+++ b/||p' "$SRC/checks/mutants/$id.patch")
  (cd "$M" && patch -p1 -F0 -N -s < "$SRC/checks/mutants/$id.patch") || fail "$id.patch does not apply"
  [ "$(diff -rq "$SRC/compiler" "$M/compiler"; diff -rq "$SRC/checks" "$M/checks"; diff -rq "$SRC/specs" "$M/specs")" = \
    "Files $SRC/$target and $M/$target differ" ] || fail "$id.patch changed more than $target"
  db=coll_$(printf '%s' "$id" | tr -d '-' | tr 'A-Z' 'a-z')
  mrc=0
  coll_leg "$M" "$db" "$M/out" "$@" > "$D/$id.out" 2>&1 || mrc=$?
  sed "s/^/  $id: /" "$D/$id.out" | cut -c1-240 | head -12
  [ $mrc -eq 1 ]
}

mutant CP-1 total && grep -Fxq 'MISMATCH key utf8mb3_general_ci cp U+E9' "$D/CP-1.out" ||
  fail "NOT KILLED CP-1"
echo "KILLED CP-1: one perturbed entry in the generated key function turns the total cross-check red"
mutant QM-03 corpus dup && grep -q '^MISMATCH corpus name_eq ' "$D/QM-03.out" &&
  grep -Fq "MISMATCH dup handles INSERT INTO handles (handle, owner) VALUES ('abc', 1), ('ABC ', 9): expected ok (Q-conc), PostgreSQL 23505 handles_pkey" "$D/QM-03.out" ||
  fail "NOT KILLED QM-03"
echo "KILLED QM-03: PAD axiom dropped -> corpus and UNIQUE dup cases red"
mutant QM-05 corpus && grep -q '^MISMATCH corpus name_eq ' "$D/QM-05.out" || fail "NOT KILLED QM-05"
echo "KILLED QM-05: citext rendered -> collation corpus red"
mutant QM-44 corpus && grep -q '^MISMATCH corpus reach ' "$D/QM-44.out" || fail "NOT KILLED QM-44"
echo "KILLED QM-44: fixpoint dedupe by raw equality -> recursive corpus case red"
mutant CP-3 corpus && grep -q '^MISMATCH corpus group_name_bin p=abc: ' "$D/CP-3.out" || fail "NOT KILLED CP-3"
echo "KILLED CP-3: key-class representative = first row -> corpus group_name_bin red"
mutant QM-16b corpus && grep -q '^MISMATCH corpus contains_name code=A: ' "$D/QM-16b.out" || fail "NOT KILLED QM-16b"
echo "KILLED QM-16b: contains as a substring over binary weights -> boundary-straddling corpus row red"
echo "PASS collation (G2-22b′, G2-26′): base green; CP-1, QM-03, QM-05, QM-44, CP-3 and QM-16b killed ($(( $(date +%s) - t0 )) s)"
