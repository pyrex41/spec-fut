#!/bin/sh
# q-mutants (G2-05; G2-DESIGN §6 mutant table, Critic C13): the Q-IR must-fail
# suite, written like g1-mutants (checks/check-interp-mutants.sh). Run from the
# source root (the flake check does `cd <source>`); the source tree is never
# written to.
#
#   sh checks/check-q-mutants.sh            the whole suite (exit 0 = all met)
#   sh checks/check-q-mutants.sh --one ID   internal: one mutant or control,
#                                           run under `timeout` by the suite
#
# Every mutant runs in its own scratch copy of the tree under one temp dir
# (removed at exit). It applies ONE patch from checks/mutants/ with
# `patch -p1 -F0 -N` (no fuzz: a patch that no longer applies exactly is a
# harness error, not a pass); the suite then asserts that exactly the patch's
# one target file changed and that sha256(specs/*.json) is unchanged.
#
# Catchers are properties of a tree. Each returns 0 when it HOLDS (the unmutated
# behaviour), 1 when it FIRES with the signature the catcher stands for, and 2
# for anything else (an anomaly: NOT fired for a mutant, a failure for the base).
# They reproduce the `query` check's steps (checks/check-query.sh), no nested nix:
#   qc_sym  step 2, the Q-sym domain: `racket compiler/q-compiler.rkt --json` on
#           specs/queries.json verifies every `opt` against its `spec`
#           (verify-q-equiv) and tenant non-interference (q-rules ->
#           verify-tenant-noninterference), both q-interp under Q-sym. Fires on a
#           query-sequent / tenant-isolation diagnostic for list_unfrozen_accounts
#           (under QM-00 its spec's `tenant_id = ? AND frozen = 0` becomes an OR
#           and leaks other tenants' rows; the policy check runs before the
#           equivalence check, so that is the first diagnostic).
#   conc    step 5, the Q-conc domain: checks/q-oracle.rkt --expected (q-interp
#           under Q-conc) against the SQLite answers of the UNMUTATED tree's SQL
#           (rendered and run once, in the base step: under QM-00 q-compiler
#           itself refuses to render). Fires when the oracle runs and differs.
#   ni      G2-27: checks/q-ni-project.rkt on the checks/q-ni-project*.json fixture (project
#           non-interference over the declared context key, Q-sym). Fires when exactly one
#           leak, status_labels_unkeyed_join (through issue_status), is not refuted.
#   gate    checks/check-q-single-semantics.sh (QM-18). Fires with the rules
#           banned-name, pred-dispatch and db-scan for compiler/q-core.rkt.
#   gatek   the same gate (G2-22b′, CP-2). Fires with the rule key-fn for
#           compiler/q-render.rkt (a hand-written key function beside coll-pg's).
#   (G2-20, the NULL/3VL corpus checks/qnull; check-query.sh step 6)
#   nsym    Q-sym on the NULL corpus: q-compiler --json on checks/qnull. Fires on
#           query-equiv / bag-equivalence for not_in_null_sym (its `opt` is the
#           always-empty filter, valid only if NOT over U is U and NOT IN with a
#           NULL member is never T).
#   nconc   Q-conc on the NULL corpus: checks/q-oracle.rkt --corpus against the
#           SQLite answers of the UNMUTATED tree's SQL (rendered once, in the base
#           step). Fires when the oracle runs and differs.
#   rules   the q-rules units (raco test compiler/q-rules.rkt). Fires when they
#           fail with a failing test case named for the mutant ($RULES_SIG, e.g.
#           "QM-27 ..."), the static-judgment catchers of G2-DAG G2-20.
# Rules:
#   base   every property HOLDS on the unmutated tree (no catcher is vacuous),
#          and the base Q-conc oracle equals the base SQLite answers;
#   mutant every listed catcher FIRES ("KILLED"); the listed must-hold
#          properties hold; otherwise "NOT KILLED";
#   qnoop  a comment-only patch to q-interp.rkt, run with QM-00's catchers, must
#          be NOT KILLED with no catcher fired (control of the controls).
# G2-20: QM-01 (NOT U = T) and QM-02 (NOT IN ignores NULL members), both in
# q-interp.rkt, must be killed by nsym and nconc; QM-27 (no-zero-date-literal
# disabled, q-rules.rkt) and QM-28 (left-join NULL-extension not derived, so the
# is-null ban reads a base column, q-core.rkt) by the q-rules units. G2-21′: QM-29
# (no-int-slash disabled, q-rules.rkt) by the q-rules units. G2-23′: QM-32 (no-div-in-dml
# disabled) and QM-33 (unsigned-arith-proved disabled), q-rules.rkt, by the q-rules units.
# G2-22b′: QM-11p (coll-explicit disabled), QM-30 (opaque-store disabled) and QM-31
# (ascii-required disabled), all q-rules.rkt, by the q-rules units; CP-4 (coll-fixpoint-step
# narrowed back to a column under its own collate, q-rules.rkt) by the q-rules units CP-4 (incl.
# checks/qcoll must_reject); CP-5 (a column under nested collates lost by pred-cmps, q-rules.rkt)
# by the q-rules units CP-5; CP-2 (a second key function in q-render.rkt) by the gate (gatek).
# G2-26′: QM-16 (contains pads: q-coll's matcher rtrims, q-coll.rkt) and QM-34 (like-param-refined
# disabled, q-rules.rkt), each by its q-rules unit (QM-16 is invisible to the PG corpus under LR-09).
# G2-34: QM-19 (err-cooccur accepts co-occurring classes mapped to different responses, q-rules.rkt)
# by the q-rules units.
# G2-24′: QM-13 (keyset-total accepts a nullable key with no nulls clause), QM-23
# (limit-needs-total-order disabled) and QM-26 (no-offset-literal disabled), all q-rules.rkt, by the
# q-rules units (QM-13 and QM-23 also through checks/qpage's must_reject entries).
# G2-25′: QM-24 (fd-group disabled) and QM-36 (enum-agg-order disabled: enum min/max by declaration
# index), both q-rules.rkt, by the q-rules units (QM-24 also through checks/qagg's must_reject entries).
# QM-00 (`and` as `or` in q-interp.rkt) must be killed in BOTH domains: qc_sym
# (Q-sym) and conc (Q-conc) fire independently. (The `query` check's unit tests,
# step 1, also fail on it, in q-core.rkt tests 1 and 5; the check owner's
# must-fail control applies QM-00 to a scratch tree and runs `query`.)
set -u

SRC=$(pwd)
PER_TIMEOUT=900

sha() { if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }

# ---- properties (all take the tree dir T) ---------------------------------------
prop_qc_sym() {
  T=$1
  rc=0
  (cd "$T" && racket compiler/q-compiler.rkt --json specs/q-schema.json specs/queries.json "$T/qc-out") \
    > "$T/qc.out" 2> "$T/qc.err" || rc=$?
  echo "  qc_sym: q-compiler rc=$rc stdout '$(head -c 80 "$T/qc.out")' stderr '$(head -c 160 "$T/qc.err")'" >> "$T/asserts.txt"
  [ $rc -eq 0 ] && [ "$(cat "$T/qc.out")" = '{"ok":true}' ] && return 0
  [ $rc -eq 1 ] && grep -Fq '"stage":"query-sequent"' "$T/qc.err" && grep -Fq '"rule":"tenant-isolation"' "$T/qc.err" \
    && grep -Fq '"transition":"list_unfrozen_accounts"' "$T/qc.err" && grep -Fq '"ok":false' "$T/qc.err" && return 1
  return 2
}

prop_conc() {
  T=$1
  rc=0
  (cd "$T" && racket checks/q-oracle.rkt --expected specs/q-schema.json specs/queries.json) \
    > "$T/oracle.out" 2> "$T/oracle.err" || rc=$?
  [ $rc -eq 0 ] && [ -s "$T/oracle.out" ] || { echo "  conc: q-oracle rc=$rc: $(head -c 160 "$T/oracle.err")" >> "$T/asserts.txt"; return 2; }
  if cmp -s "$W/sqlite.out" "$T/oracle.out"; then
    echo "  conc: Q-conc oracle = base SQLite ($(grep -c '^CASE ' "$T/oracle.out") cases)" >> "$T/asserts.txt"; return 0
  fi
  echo "  conc: Q-conc oracle differs from base SQLite: $(cmp "$W/sqlite.out" "$T/oracle.out" 2>&1 | head -1)" >> "$T/asserts.txt"
  return 1
}

prop_nsym() {
  T=$1
  rc=0
  (cd "$T" && racket compiler/q-compiler.rkt --json checks/qnull/schema.json checks/qnull/queries.json "$T/nqc-out") \
    > "$T/nqc.out" 2> "$T/nqc.err" || rc=$?
  echo "  nsym: q-compiler (NULL corpus) rc=$rc stdout '$(head -c 80 "$T/nqc.out")' stderr '$(head -c 160 "$T/nqc.err")'" >> "$T/asserts.txt"
  [ $rc -eq 0 ] && [ "$(cat "$T/nqc.out")" = '{"ok":true}' ] && return 0
  [ $rc -eq 1 ] && grep -Fq '"stage":"query-equiv"' "$T/nqc.err" && grep -Fq '"rule":"bag-equivalence"' "$T/nqc.err" \
    && grep -Fq '"transition":"not_in_null_sym"' "$T/nqc.err" && grep -Fq '"ok":false' "$T/nqc.err" && return 1
  return 2
}

prop_nconc() {
  T=$1
  rc=0
  (cd "$T" && racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --expected checks/qnull/schema.json checks/qnull/queries.json) \
    > "$T/noracle.out" 2> "$T/noracle.err" || rc=$?
  [ $rc -eq 0 ] && [ -s "$T/noracle.out" ] || { echo "  nconc: q-oracle rc=$rc: $(head -c 160 "$T/noracle.err")" >> "$T/asserts.txt"; return 2; }
  if cmp -s "$W/nsqlite.out" "$T/noracle.out"; then
    echo "  nconc: Q-conc oracle = base SQLite on the NULL corpus ($(grep -c '^CASE ' "$T/noracle.out") cases)" >> "$T/asserts.txt"; return 0
  fi
  echo "  nconc: Q-conc oracle differs from base SQLite on the NULL corpus: $(cmp "$W/nsqlite.out" "$T/noracle.out" 2>&1 | head -1)" >> "$T/asserts.txt"
  return 1
}

prop_rules() {
  T=$1
  [ -f "$T/rules.log" ] || { (cd "$T" && raco test compiler/q-rules.rkt) > "$T/rules.log" 2>&1; echo $? > "$T/rules.rc"; }
  rc=$(cat "$T/rules.rc")
  echo "  rules: raco test compiler/q-rules.rkt rc=$rc: $(tail -1 "$T/rules.log")" >> "$T/asserts.txt"
  [ "$rc" -eq 0 ] && grep -Eq '^[0-9]+ tests? passed' "$T/rules.log" && return 0
  [ "$rc" -ne 0 ] && [ -n "${RULES_SIG:-}" ] && grep -B1 -A0 '^FAILURE' "$T/rules.log" | grep -q "^$RULES_SIG " && return 1
  return 2
}

prop_gate() {
  T=$1
  rc=0
  sh "$T/checks/check-q-single-semantics.sh" "$T" > "$T/gate.log" 2>&1 || rc=$?
  echo "  gate: rc=$rc: $(tail -1 "$T/gate.log")" >> "$T/asserts.txt"
  [ $rc -eq 0 ] && grep -Eq '^PASS check-q-single-semantics' "$T/gate.log" && return 0
  [ $rc -eq 1 ] \
    && grep -Eq '^check-q-single-semantics: FAIL banned-name compiler/q-core.rkt ' "$T/gate.log" \
    && grep -Eq '^check-q-single-semantics: FAIL pred-dispatch compiler/q-core.rkt ' "$T/gate.log" \
    && grep -Eq '^check-q-single-semantics: FAIL db-scan compiler/q-core.rkt ' "$T/gate.log" \
    && grep -Eq '^FAIL check-q-single-semantics' "$T/gate.log" && return 1
  return 2
}

prop_gatek() {
  T=$1
  rc=0
  sh "$T/checks/check-q-single-semantics.sh" "$T" > "$T/gatek.log" 2>&1 || rc=$?
  echo "  gatek: rc=$rc: $(tail -1 "$T/gatek.log")" >> "$T/asserts.txt"
  [ $rc -eq 0 ] && grep -Eq '^PASS check-q-single-semantics' "$T/gatek.log" && return 0
  [ $rc -eq 1 ] \
    && grep -Eq '^check-q-single-semantics: FAIL key-fn compiler/q-render.rkt ' "$T/gatek.log" \
    && grep -Eq '^FAIL check-q-single-semantics' "$T/gatek.log" && return 1
  return 2
}

prop_ni() {
  T=$1
  rc=0
  (cd "$T" && racket checks/q-ni-project.rkt checks/q-ni-project.schema.json checks/q-ni-project.queries.json \
     checks/q-ni-project-leaks.queries.json) > "$T/ni.out" 2>&1 || rc=$?
  echo "  ni: q-ni-project rc=$rc: $(tail -1 "$T/ni.out")" >> "$T/asserts.txt"
  [ $rc -eq 0 ] && grep -Fxq 'PASS q-ni-project' "$T/ni.out" && return 0
  [ $rc -eq 1 ] && grep -Fxq 'LEAK NOT FOUND status_labels_unkeyed_join' "$T/ni.out" \
    && grep -Fxq 'FAIL q-ni-project: 1' "$T/ni.out" && return 1
  return 2
}

# ---- trees ----------------------------------------------------------------------
# Compiled modules go under $PLTCOMPILEDROOTS, never into the tree; Rosette is
# compiled once (by the base step) and shared by every tree.
make_tree() {
  (cd "$1" && raco make compiler/q-compiler.rkt checks/q-oracle.rkt checks/q-ni-project.rkt) > "$1.make.log" 2>&1 || true
}

patched_tree() { # $1 id, $2 patch file name
  T="$W/t-$1"
  rm -rf "$T"; cp -R "$W/base" "$T"
  target=$(sed -n 's|^+++ b/||p' "$SRC/checks/mutants/$2")
  [ "$(printf '%s\n' "$target" | grep -c .)" = 1 ] || { echo "harness: $2 must patch exactly one file"; exit 2; }
  (cd "$T" && patch -p1 -s -F0 -N < "$SRC/checks/mutants/$2") > "$T.patch.log" 2>&1 \
    || { echo "harness: $2 does not apply exactly: $(cat "$T.patch.log")"; exit 2; }
  changed=$(diff -rq "$W/base" "$T")
  [ "$changed" = "Files $W/base/$target and $T/$target differ" ] \
    || { echo "harness: $2 changed more than $target: $changed"; exit 2; }
  for f in "$W"/base/specs/*.json; do
    [ "$(sha "$f")" = "$(sha "$T/specs/$(basename "$f")")" ] || { echo "harness: $2 changed $f"; exit 2; }
  done
  echo "  $2: applies with no fuzz, changes only $target; specs/*.json sha256 unchanged"
  make_tree "$T"
}

verdict() { # $1 id, $2 tree; then FIRE list, "--", HOLD list
  id=$1 T=$2; shift 2
  mode=fire missed="" firedn=0 bad=""
  for p in "$@"; do
    [ "$p" = -- ] && { mode=hold; continue; }
    "prop_$p" "$T"; r=$?
    if [ $mode = fire ]; then
      if [ $r = 1 ]; then echo "  fired   $p"; firedn=$((firedn+1)); else echo "  MISSED  $p (property rc=$r)"; missed="$missed $p"; fi
    else
      if [ $r = 0 ]; then echo "  holds   $p"; else echo "  BROKEN  $p (must hold; property rc=$r)"; bad="$bad $p"; fi
    fi
  done
  [ -f "$T/asserts.txt" ] && cat "$T/asserts.txt"
  echo "FIRED_COUNT $firedn"
  if [ -z "$missed" ] && [ -z "$bad" ]; then echo "KILLED $id"; return 0; fi
  echo "NOT KILLED $id (missed:${missed:- none}; broken:${bad:- none})"
  return 1
}

QM00_FIRE="qc_sym conc"
QM00_HOLD="gate"
NULL_HOLD="qc_sym conc gate rules"

one() {
  id=$1
  case "$id" in
  base)
    T="$W/t-base"; rm -rf "$T"; cp -R "$W/base" "$T"; make_tree "$T"
    fail=0
    for p in qc_sym conc ni gate nsym nconc rules; do
      "prop_$p" "$T"; r=$?
      if [ $r = 0 ]; then echo "  holds   $p"; else echo "  BROKEN  $p on the unmutated tree (rc=$r)"; fail=1; fi
    done
    cat "$T/asserts.txt"
    [ $fail = 0 ] && echo "PASS base" && return 0
    echo "FAIL base"; return 1;;
  QM-00|qnoop)
    patched_tree "$id" "$id.patch"
    # shellcheck disable=SC2086
    verdict "$id" "$T" $QM00_FIRE -- $QM00_HOLD;;
  QM-18)
    patched_tree QM-18 QM-18.patch
    verdict QM-18 "$T" gate -- qc_sym conc;;
  QM-17)
    patched_tree QM-17 QM-17.patch
    verdict QM-17 "$T" ni -- qc_sym conc gate;;
  QM-01|QM-02)
    patched_tree "$id" "$id.patch"
    # shellcheck disable=SC2086
    verdict "$id" "$T" nsym nconc -- $NULL_HOLD;;
  QM-27)
    patched_tree QM-27 QM-27.patch
    RULES_SIG=QM-27 verdict QM-27 "$T" rules -- qc_sym conc gate nsym nconc;;
  QM-29)
    # G2-21′: the no-int-slash judgment disabled (q-rules.rkt); the `/` query falls to typing.
    patched_tree QM-29 QM-29.patch
    RULES_SIG=QM-29 verdict QM-29 "$T" rules -- qc_sym conc gate nsym nconc;;
  QM-19)
    # G2-34: err-cooccur (q-rules.rkt) accepts two co-occurring classes mapped to different
    # responses; its q-rules unit names the mutant. No query is a DML statement.
    patched_tree QM-19 QM-19.patch
    RULES_SIG=QM-19 verdict QM-19 "$T" rules -- qc_sym conc gate nsym nconc;;
  QM-32|QM-33)
    # G2-23′: the DML judgments no-div-in-dml (QM-32) and unsigned-arith-proved (QM-33) disabled
    # (q-rules.rkt); no query is a DML statement, so every query property must hold.
    patched_tree "$id" "$id.patch"
    RULES_SIG=$id verdict "$id" "$T" rules -- qc_sym conc gate nsym nconc;;
  QM-13|QM-23|QM-26|QM-24|QM-36)
    # G2-24′: keyset-total's nulls clause (QM-13), limit-needs-total-order (QM-23) and
    # no-offset-literal (QM-26) disabled (q-rules.rkt); their q-rules units name the mutant.
    # G2-25′: fd-group (QM-24) and enum-agg-order (QM-36) disabled (q-rules.rkt), likewise.
    patched_tree "$id" "$id.patch"
    RULES_SIG=$id verdict "$id" "$T" rules -- qc_sym conc gate nsym nconc;;
  QM-11p|QM-30|QM-31|CP-4|CP-5|QM-16|QM-34)
    # G2-22b′: a collation judgment disabled (q-rules.rkt); its q-rules unit names the mutant.
    patched_tree "$id" "$id.patch"
    RULES_SIG=$id verdict "$id" "$T" rules -- qc_sym conc gate nsym nconc;;
  CP-2)
    # G2-22b′: a hand-written key function in q-render.rkt; the extended gate's key-fn rule.
    patched_tree CP-2 CP-2.patch
    verdict CP-2 "$T" gatek -- qc_sym conc rules;;
  QM-28)
    # The typing mutant also makes q-compiler reject checks/qnull's anti_join, so
    # nsym is not a must-hold here.
    patched_tree QM-28 QM-28.patch
    RULES_SIG=QM-28 verdict QM-28 "$T" rules -- qc_sym conc gate nconc;;
  *) echo "harness: unknown id $id"; exit 2;;
  esac
}

# ---- entry ------------------------------------------------------------------------
if [ "${1:-}" = --one ]; then
  [ -n "${W:-}" ] && [ -d "$W/base" ] && [ -s "$W/sqlite.out" ] && [ -s "$W/nsqlite.out" ] || { echo "harness: --one runs only under the suite"; exit 2; }
  one "$2"
  exit $?
fi
[ $# -eq 0 ] || { echo "usage: sh checks/check-q-mutants.sh"; exit 2; }

W=$(mktemp -d)
trap 'chmod -R u+w "$W" 2>/dev/null; rm -rf "$W"' EXIT
export W SRC
export PLTCOMPILEDROOTS="$W/zo:" PLTUSERHOME="$W/home"

mkdir -p "$W/base"
cp -R "$SRC/." "$W/base/"
chmod -R u+w "$W/base"
(cd "$W/base" && raco make compiler/q-compiler.rkt checks/q-oracle.rkt checks/q-ni-project.rkt compiler/q-rules.rkt) \
  || { echo "FAIL: raco make on the base tree"; exit 1; }

# The unmutated tree's SQL, run once on SQLite over the seeded fixture: the
# reference answers of the `conc` catcher (check-query.sh steps 2-5).
B="$W/base"
S="$W/sql"
mkdir -p "$S"
(cd "$B" && racket compiler/q-compiler.rkt specs/q-schema.json specs/queries.json "$S") > "$W/sql.log" 2>&1 \
  || { echo "FAIL: q-compiler on the base tree: $(head -5 "$W/sql.log")"; exit 1; }
sqlite3 "$S/ledger.sqlite" < "$S/schema_sqlite.sql" \
  && (cd "$B" && racket checks/q-oracle.rkt --seed-sql specs/q-schema.json) | sqlite3 "$S/ledger.sqlite" \
  && (cd "$B" && racket checks/q-oracle.rkt --plan) > "$S/plan.tsv" \
  || { echo "FAIL: seeding the base SQLite database"; exit 1; }
sq_cflags=""
sq_ldflags="-lsqlite3"
if command -v pkg-config >/dev/null 2>&1 && pkg-config --exists sqlite3 2>/dev/null; then
  sq_cflags=$(pkg-config --cflags sqlite3)
  sq_ldflags=$(pkg-config --libs sqlite3)
fi
# shellcheck disable=SC2086
cc -std=c99 -Wall -Wextra -Werror $sq_cflags "$B/checks/q_sqlite_runner.c" $sq_ldflags -o "$W/q-sqlite" \
  || { echo "FAIL: building q_sqlite_runner.c"; exit 1; }
"$W/q-sqlite" "$S/ledger.sqlite" "$S/queries_sqlite.sql" "$S/plan.tsv" > "$W/sqlite.out" \
  || { echo "FAIL: running the base SQL on SQLite"; exit 1; }
[ -s "$W/sqlite.out" ] || { echo "FAIL: empty base SQLite answers"; exit 1; }
echo "base SQLite answers: $(grep -c '^CASE ' "$W/sqlite.out") cases, sha256 $(sha "$W/sqlite.out")"

# G2-20: the same for the NULL/3VL corpus (checks/qnull): the reference answers
# of the `nconc` catcher (check-query.sh step 6).
N="$W/nsql"
mkdir -p "$N"
(cd "$B" && racket compiler/q-compiler.rkt checks/qnull/schema.json checks/qnull/queries.json "$N") > "$W/nsql.log" 2>&1 \
  || { echo "FAIL: q-compiler on the base tree (NULL corpus): $(head -5 "$W/nsql.log")"; exit 1; }
sqlite3 "$N/qnull.sqlite" < "$N/schema_sqlite.sql" \
  && (cd "$B" && racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --seed-sql checks/qnull/schema.json) | sqlite3 "$N/qnull.sqlite" \
  && (cd "$B" && racket checks/q-oracle.rkt --corpus checks/qnull/corpus.json --plan) > "$N/plan.tsv" \
  || { echo "FAIL: seeding the base SQLite database (NULL corpus)"; exit 1; }
"$W/q-sqlite" "$N/qnull.sqlite" "$N/queries_sqlite.sql" "$N/plan.tsv" > "$W/nsqlite.out" \
  || { echo "FAIL: running the base SQL on SQLite (NULL corpus)"; exit 1; }
grep -q '\\N' "$W/nsqlite.out" || { echo "FAIL: no NULL cell in the base NULL-corpus answers"; exit 1; }
echo "base SQLite answers (NULL corpus): $(grep -c '^CASE ' "$W/nsqlite.out") cases, sha256 $(sha "$W/nsqlite.out")"

overall=0
summary=""
for id in base QM-00 QM-18 QM-17 QM-01 QM-02 QM-27 QM-28 QM-29 QM-32 QM-33 QM-19 QM-11p QM-30 QM-31 CP-4 CP-5 QM-16 QM-34 CP-2 QM-13 QM-23 QM-26 QM-24 QM-36 qnoop; do
  echo "== $id"
  t0=$(date +%s)
  rc=0
  timeout "$PER_TIMEOUT" sh "$SRC/checks/check-q-mutants.sh" --one "$id" > "$W/log-$id" 2>&1 || rc=$?
  cat "$W/log-$id"
  secs=$(( $(date +%s) - t0 ))
  case "$id:$rc" in
    qnoop:1)
      if grep -Fxq 'NOT KILLED qnoop (missed: qc_sym conc; broken: none)' "$W/log-$id" \
         && grep -Fxq 'FIRED_COUNT 0' "$W/log-$id"; then line="ok    qnoop reported NOT KILLED, no catcher fired (control of the controls)"
      else line="FAIL  qnoop: NOT KILLED but some catcher fired or a must-hold broke"; overall=1; fi;;
    qnoop:*) line="FAIL  qnoop: expected NOT KILLED, rc=$rc"; overall=1;;
    *:0) line="ok    $id";;
    *:124) line="FAIL  $id: timed out after ${PER_TIMEOUT}s"; overall=1;;
    QM*:1) line="NOT KILLED $id"; overall=1;;
    *) line="FAIL  $id: rc=$rc"; overall=1;;
  esac
  echo "$line (${secs}s)"
  summary="$summary
$line (${secs}s)"
done
echo "== q-mutants summary$summary"
if [ $overall -eq 0 ]; then echo "PASS q-mutants: QM-00 killed in both domains (Q-sym and Q-conc), QM-18 killed by the single-semantics gate, QM-17 killed by project non-interference (ni), QM-01 and QM-02 killed on the NULL corpus in both domains, QM-27, QM-28, QM-29, QM-32, QM-33, QM-19, QM-11p, QM-30, QM-31, CP-4, CP-5, QM-16, QM-34, QM-13, QM-23, QM-26, QM-24 and QM-36 killed by the q-rules units, CP-2 killed by the key-function gate; qnoop not killed"
else echo "FAIL q-mutants"; fi
exit $overall
