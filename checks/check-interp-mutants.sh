#!/bin/sh
# g1-mutants (G1-13): the must-fail suite of G1-DESIGN §11.3/§11.4, with the
# Critic S1/S5 controls. Run from the source root (the flake check does
# `cd <source>`); the source tree is never written to.
#
#   sh checks/check-interp-mutants.sh          the whole suite (exit 0 = all met)
#   sh checks/check-interp-mutants.sh --one ID internal: one mutant or control,
#                                              run under `timeout` by the suite
#
# Every mutant and control runs in its own scratch copy of the tree under one
# temp dir (removed at exit). A mutant applies ONE patch from checks/mutants/
# with `patch -p1 -F0 -N` (no fuzz: a patch that no longer applies exactly is a
# harness error, not a pass), then the suite asserts that exactly the patch's one
# target file changed and that sha256(specs/*.json) is unchanged.
#
# Catchers are properties of a built tree. Each property returns 0 when it HOLDS
# (the unmutated behaviour), 1 when it FIRES with the specific signature that
# the catcher stands for (e.g. "GOLDEN FAIL", a pinned diagnostic, a pinned DST
# invariant), and 2 for anything else (an anomaly: counts as NOT fired for a
# mutant and as a failure for the base tree). Rules:
#   base      every property HOLDS on the unmutated tree (no catcher is vacuous),
#             and mutant-build.rkt's bypass build and oracle equal the real
#             compiler's output and the G1-03 oracle goldens;
#   mutant    every listed catcher FIRES ("KILLED"); the listed must-hold
#             properties hold; otherwise "NOT KILLED";
#             G2-18: M1 (and the noop canary's list) also by the goldens through
#             specs/ledger.k2.json and ledger-v2.k2.json (golden_k2_v1/v2);
#             G2-16: KM-15 by the ledger goldens and the abi-width header (G2-DESIGN §6.4);
#             G2-14: KM-13 and KM-14 (G2-15: KM-11, KM-12, KM-17, KM-18; G2-17: KM-16) are caught by unit fixtures run with
#             raco test in the patched tree (prop_unit), which hold on base;
#   noop      a comment-only patch run with M1's catchers must be NOT KILLED with
#             no catcher fired (control of the controls);
#   controls  alpha-rename, shape variants (1 and 3 state fields), determinism
#             (+ its hook control), purity (+ P1), purity2 (G2-08: the
#             spec-derived denylist, P2 + the `state` fixture), lint (+ L1),
#             width (G1-14: a 5-cell spec through the unedited platforms, + W1)
#             must pass.
#
# The catchers reproduce the production checks' steps (no nested nix): the same
# checks/check-golden.sh and goldens, the same cc flags as check-ledger.sh and
# check-dst.sh, and the literal check-ledger.sh assertions, evaluated directly on
# the C worker and on ledger_ref:step (each literal is grepped out of
# check-ledger.sh first; a missing literal is a harness error).
set -u

SRC=$(pwd)
PER_TIMEOUT=600

sha() { sha256sum "$1" | cut -d' ' -f1; }

# ---- property helpers (all take the tree dir T) --------------------------------
cflags_ubsan() { echo "-std=c99 -Wall -Wextra -Werror -O2 -fsanitize=$sanitizers -fno-sanitize-recover=all -fno-omit-frame-pointer"; }

# Emits into $T/a/v1 and $T/a/v2 with the real CLI; records rc and stderr.
emit_cli() {
  T=$1
  for v in v1 v2; do
    spec=specs/ledger.json; mod=ledger_ref; [ $v = v2 ] && spec=specs/ledger-v2.json && mod=ledger_ref_v2
    mkdir -p "$T/a/$v"
    (cd "$T" && racket compiler/compiler.rkt --json --module $mod "$spec" "$T/a/$v" specs/ledger-policy.rkt) \
      > "$T/compile-$v.out" 2> "$T/compile-$v.err"
    echo $? > "$T/compile-$v.rc"
  done
  (cd "$T" && racket compiler/rollout-compiler.rkt "$T/a/v1") > /dev/null 2>&1
}

# Emits with checks/mutant-build.rkt (no kir-verify, no TV) into $T/a.
emit_bypass() {
  T=$1
  for v in v1 v2; do
    spec=specs/ledger.json; [ $v = v2 ] && spec=specs/ledger-v2.json
    rm -rf "$T/a/$v"; mkdir -p "$T/a/$v"
    (cd "$T" && racket checks/mutant-build.rkt build "$spec" "$T/a/$v" specs/ledger-policy.rkt) \
      > "$T/bypass-$v.log" 2>&1 || echo "bypass build $v failed (see $T/bypass-$v.log)"
  done
  (cd "$T" && racket compiler/rollout-compiler.rkt "$T/a/v1") > /dev/null 2>&1
}

oracle_cli() {
  T=$1
  mkdir -p "$T/o/v1" "$T/o/v2"
  (cd "$T" && racket checks/oracle.rkt specs/ledger.json "$T/o/v1") > "$T/oracle-v1.log" 2>&1
  (cd "$T" && racket checks/oracle.rkt specs/ledger-v2.json "$T/o/v2") > "$T/oracle-v2.log" 2>&1
}

oracle_bypass() {
  T=$1
  mkdir -p "$T/o/v1" "$T/o/v2"
  (cd "$T" && racket checks/mutant-build.rkt oracle specs/ledger.json "$T/o/v1" specs/ledger-policy.rkt) > "$T/oracle-v1.log" 2>&1
  (cd "$T" && racket checks/mutant-build.rkt oracle specs/ledger-v2.json "$T/o/v2" specs/ledger-policy.rkt) > "$T/oracle-v2.log" 2>&1
}

# Builds (once) the UBSan -O2 worker of check-ledger.sh from $T/a/v1.
worker() {
  T=$1
  [ -f "$T/x-worker" ] && return 0
  (cd "$T" && cc $(cflags_ubsan) -I"$T/a/v1" -Iworker worker/worker_app.c worker/platform_posix.c \
     -o "$T/x-worker") > "$T/worker.log" 2>&1
}

# Compiles (once) the runtime modules and $T/a/v1's ledger_ref into $T/beam,
# with check-ledger.sh's erlc -Werror.
beam() {
  T=$1
  [ -f "$T/beam/ledger_ctl.beam" ] && [ -f "$T/beam/ledger_ref.beam" ] && return 0
  mkdir -p "$T/beam"
  (cd "$T" && erlc -Werror -o "$T/beam" runtime/ledger_wire.erl runtime/ledger_journal.erl runtime/ledger_store.erl \
      "$T/a/v1/ledger_rollout.erl" "$T/a/v1/ledger_ref.erl" runtime/ledger_transport_port.erl runtime/ledger_ctl.erl \
    && erlc -Werror -pa "$T/beam" -o "$T/beam" runtime/ledger_store_journal.erl) > "$T/beam.log" 2>&1
}

# property: the CLI compile of v1 and v2 succeeds with stdout {"ok":true}.
# Fires when BOTH fail with the diagnostic (stage, rule, transition) in $2..$4.
prop_compile() {
  T=$1
  ok=0 fired=0
  for v in v1 v2; do
    if [ "$(cat "$T/compile-$v.rc")" = 0 ] && [ "$(cat "$T/compile-$v.out")" = '{"ok":true}' ]; then ok=$((ok+1))
    elif [ $# -eq 4 ] && grep -Fq "\"stage\":\"$2\"" "$T/compile-$v.err" && grep -Fq "\"rule\":\"$3\"" "$T/compile-$v.err" \
         && grep -Fq "\"transition\":$4" "$T/compile-$v.err" && grep -Fq '"ok":false' "$T/compile-$v.err"; then fired=$((fired+1))
    fi
  done
  [ $ok = 2 ] && return 0
  [ $fired = 2 ] && return 1
  return 2
}

golden() { # $1 T, $2 v1|v2
  [ -f "$1/o/$2/oracle-expected" ] || return 2
  g=ledger-v1; [ "$2" = v2 ] && g=ledger-v2
  sh "$SRC/checks/check-golden.sh" files "$SRC/checks/golden/$g.sha256" "$1/o/$2" > "$1/golden-$2.log" 2>&1 && return 0
  grep -Eq "^GOLDEN FAIL: $SRC/checks/golden/$g.sha256: [0-9]+ of [0-9]+ artifacts differ" "$1/golden-$2.log" && return 1
  return 2
}
prop_golden_v1() { golden "$1" v1; }
prop_golden_v2() { golden "$1" v2; }
# G2-18 (G2-DAG row G2-18 must-fail control): the same goldens through the ledger
# re-expressed in the K-IR v2 language. checks/oracle.rkt runs (once per tree) on
# specs/ledger.k2.json and ledger-v2.k2.json into $T/ok2/<v>.
golden_k2() { # $1 T, $2 v1|v2
  T=$1 spec=specs/ledger.k2.json g=ledger-v1; [ "$2" = v2 ] && spec=specs/ledger-v2.k2.json g=ledger-v2
  if [ ! -d "$T/ok2/$2" ]; then
    mkdir -p "$T/ok2/$2"
    (cd "$T" && racket checks/oracle.rkt "$spec" "$T/ok2/$2") > "$T/oracle-k2-$2.log" 2>&1
  fi
  [ -f "$T/ok2/$2/oracle-expected" ] || return 2
  sh "$SRC/checks/check-golden.sh" files "$SRC/checks/golden/$g.sha256" "$T/ok2/$2" > "$T/golden-k2-$2.log" 2>&1 && return 0
  grep -Eq "^GOLDEN FAIL: $SRC/checks/golden/$g.sha256: [0-9]+ of [0-9]+ artifacts differ" "$T/golden-k2-$2.log" && return 1
  return 2
}
prop_golden_k2_v1() { golden_k2 "$1" v1; }
prop_golden_k2_v2() { golden_k2 "$1" v2; }

# property: the worker answers the v1 oracle corpus exactly (check-ledger.sh's cmp).
prop_cmp_v1() {
  T=$1
  [ -f "$T/o/v1/oracle-expected" ] || return 2
  worker "$T" || return 2
  rc=0; "$T/x-worker" < "$T/o/v1/oracle-input" > "$T/oracle-results" 2> "$T/worker-run.err" || rc=$?
  echo "  worker on the v1 oracle corpus: rc=$rc, $(cmp "$T/o/v1/oracle-expected" "$T/oracle-results" 2>&1 || true)" >> "$T/asserts.txt"
  # check-ledger.sh runs the cmp before it checks the worker's exit code.
  cmp -s "$T/o/v1/oracle-expected" "$T/oracle-results" || return 1
  [ $rc -eq 0 ] && return 0
  return 2
}

# The check-ledger.sh literal asserts, evaluated on the C worker (frame in ->
# frame out) and on ledger_ref:step. Fires when either reply differs.
assert_case() { # $1 T, $2 label, $3 literal, $4 frame in, $5 frame out, $6 erl args, $7 erl result
  grep -Fq -- "$3" "$SRC/checks/check-ledger.sh" || { echo "harness: literal '$3' not in check-ledger.sh"; exit 2; }
  worker "$1" || return 2
  beam "$1" || return 2
  c=$(printf '%s\n' "$4" | "$1/x-worker" 2>/dev/null | sed 's/ *$//')
  # F6 (G2-10): the arguments are applied to step/N with N read from abi/0.
  e=$(erl -noshell -pa "$1/beam" -eval "Args=[$6], Arity=length(maps:get(in,ledger_ref:abi())), Arity=length(Args),
io:format(\"RESULT ~w~n\",[erlang:apply(ledger_ref,step,Args)]), halt()." 2>/dev/null | sed -n 's/^RESULT //p')
  echo "  $2 C '$c' (want '$5')  Erlang $e (want $7)" >> "$1/asserts.txt"
  [ -n "$c" ] && [ -n "$e" ] || return 2
  [ "$c" = "$5" ] && [ "$e" = "$7" ] && return 0
  return 1
}
prop_a35() { assert_case "$1" a35 '{{10,0,0,0},Z,0}=Call(0,0,0,10)' "0 0 0 0 0 0 0 0 0 0 0 10" "10 0 0 0 0 0 0 0 0" \
  "{0,0,0,0},{0,0,0,0},0,0,0,10" "{{10,0,0,0},{0,0,0,0},0}"; }
prop_a51() { assert_case "$1" a51 '{Z,Z,1}=Call(1,0,0,10)' "10 0 0 0 0 0 0 0 1 0 0 10" "0 0 0 0 0 0 0 0 1" \
  "{10,0,0,0},{0,0,0,0},1,0,0,10" "{{0,0,0,0},{0,0,0,0},1}"; }
prop_a66() { assert_case "$1" a66 '{ReceiptB,FinalF,-1}=Call(0,0,0,9223372036854775807)' \
  "7 0 0 0 0 0 0 0 0 0 0 9223372036854775807" "7 0 0 0 0 0 0 0 -1" \
  "{7,0,0,0},{0,0,0,0},0,0,0,9223372036854775807" "{{7,0,0,0},{0,0,0,0},-1}"; }
prop_a69() { assert_case "$1" a69 '{ReceiptB,FrozenF,-1}=Call(1,0,0,1)' "7 0 0 0 1 0 0 0 1 0 0 1" "7 0 0 0 1 0 0 0 -1" \
  "{7,0,0,0},{1,0,0,0},1,0,0,1" "{{7,0,0,0},{1,0,0,0},-1}"; }

# property: ledger_ref:step replays the v1 oracle.terms (check-ledger.sh's Replay),
# applied with the arity read from abi/0 (F6).
prop_replay_v1() {
  T=$1
  [ -f "$T/o/v1/oracle.terms" ] || return 2
  beam "$T" || return 2
  r=$(TERMS="$T/o/v1/oracle.terms" erl -noshell -pa "$T/beam" -eval '
{ok,Cases}=file:consult(os:getenv("TERMS")),
Arity=length(maps:get(in,ledger_ref:abi())),
Ok=fun(Row)->{Args,[Exp]}=lists:split(Arity,tuple_to_list(Row)),erlang:apply(ledger_ref,step,Args)=:=Exp end,
Bad=length([x||Row<-Cases,(catch Ok(Row))=/=true]),
io:format("RESULT ~w ~w~n",[length(Cases),Bad]), halt().' 2>/dev/null | sed -n 's/^RESULT //p')
  echo "  replay v1: cases mismatches = $r" >> "$T/asserts.txt"
  [ "$r" = "10000 0" ] && return 0
  case "$r" in "10000 "[1-9]*) return 1;; esac
  return 2
}

# property: ledger_ctl (C worker + Erlang reference) answers the :35 deposit and
# stays up. Fires when it stops with active_divergence (ledger_ctl.erl dispatch).
prop_divergence() {
  T=$1
  worker "$T" || return 2
  beam "$T" || return 2
  rm -rf "$T/ctl"; mkdir -p "$T/ctl"
  r=$(WORKER="$T/x-worker" JOURNAL="$T/ctl/journal" erl -noshell -pa "$T/beam" -eval '
{ok,P}=gen_server:start(ledger_ctl,{os:getenv("WORKER"),{os:getenv("JOURNAL"),4}},[]),
M=monitor(process,P),
R=(catch gen_server:call(P,{event,0,0,0,10},5000)),
Why=receive {_,M,process,P,Reason}->Reason after 2000->alive end,
io:format("RESULT ~w ~w~n",[R,Why]), halt().' 2>/dev/null | sed -n 's/^RESULT //p')
  echo "  ledger_ctl Call(0,0,0,10): $r" >> "$T/asserts.txt"
  [ "$r" = "{{10,0,0,0},{0,0,0,0},0} alive" ] && return 0
  [ "$r" = "failed active_divergence" ] && return 1
  return 2
}

# Builds (once) check-dst.sh's simulator from $T/a/v1 (active) and $T/a/v2, with
# check-dst.sh's kir_dst.h (compiler/harness-gen.rkt over the harness sidecar).
dst() {
  T=$1
  [ -f "$T/x-dst" ] && return 0
  (cd "$T" && racket compiler/harness-gen.rkt specs/ledger.json specs/ledger.harness.json "$T/harness" \
    && cc -std=c99 -Wall -Wextra -Werror -O2 -Dworker_app=worker_app_v2 -Dstep=step_v2 \
      -I"$T/a/v2" -Iworker -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer \
      -c worker/worker_app.c -o "$T/v2.o" \
    && cc $(cflags_ubsan) -I"$T/a/v1" -I"$T/harness" -Iworker worker/worker_app.c worker/platform_dst.c "$T/v2.o" -o "$T/x-dst") \
    > "$T/dst-build.log" 2>&1
}

# property: the DST digest equals checks/golden/dst.digest. Fires only when the
# 2000 schedules pass and the digest alone differs (GOLDEN FAIL).
prop_dst_digest() {
  T=$1
  dst "$T" || return 2
  rc=0; "$T/x-dst" --digest --seed 1 --runs 2000 > "$T/digest" 2>&1 || rc=$?
  [ $rc -eq 0 ] && grep -Eqx 'PASS 2000 deterministic schedules' "$T/digest" || return 2
  grep -Eqx 'DIGEST fnv1a64 [0-9a-f]{16} seed 1 runs 2000 shadow_disagreements [0-9]+' "$T/digest" || return 2
  grep '^DIGEST' "$T/digest" | sed 's/^/  /' >> "$T/asserts.txt"
  sh "$SRC/checks/check-golden.sh" digest "$SRC/checks/golden/dst.digest" "$T/digest" > "$T/golden-dst.log" 2>&1 && return 0
  grep -Fq 'DST digest differs' "$T/golden-dst.log" && return 1
  return 2
}

# property: `dst --runs 2000` passes (check-dst.sh). Fires when it stops (exit 1,
# not a sanitizer abort) on the invariant named in $2:
#   recovered_state  platform_dst.c valid() saw an out-of-bounds acknowledged
#                    state (M4: the state is acknowledged, then checked by
#                    same(...) && valid(state) in the same step, before any
#                    later frame reaches abi_valid);
#   worker_frame     the worker refused a frame (M7: lower-c's `<` also makes
#                    kir_valid strict, so abi_valid rejects the all-zero state
#                    of step 0 and worker_app returns 2).
prop_dst_runs() {
  T=$1
  dst "$T" || return 2
  rc=0; "$T/x-dst" --runs 2000 > "$T/dst-runs" 2>&1 || rc=$?
  [ $rc -eq 0 ] && grep -Eqx 'PASS 2000 deterministic schedules' "$T/dst-runs" && return 0
  head -3 "$T/dst-runs" | sed 's/^/  dst: /' >> "$T/asserts.txt"
  [ $# -eq 2 ] && [ $rc -eq 1 ] && grep -Eq "\"invariant_violated\":\"$2\"" "$T/dst-runs" && return 1
  return 2
}

# properties: the emitted v1 kernel.c / ledger_ref.erl equal the base tree's.
prop_kernel() { [ -f "$1/a/v1/kernel.c" ] || return 2; cmp -s "$W/t-base/a/v1/kernel.c" "$1/a/v1/kernel.c" && return 0; return 1; }
prop_erl() { [ -f "$1/a/v1/ledger_ref.erl" ] || return 2; cmp -s "$W/t-base/a/v1/ledger_ref.erl" "$1/a/v1/ledger_ref.erl" && return 0; return 1; }
# G2-16 (KM-15): the emitted v1 kir_abi.h equals the base tree's.
prop_abi() { [ -f "$1/a/v1/kir_abi.h" ] || return 2; cmp -s "$W/t-base/a/v1/kir_abi.h" "$1/a/v1/kir_abi.h" && return 0; return 1; }
# G2-16 (KM-15): checks/check-abi-width.sh run in the tree passes. Fires when it
# fails on its header assertion (ABI_IN_WORDS/ABI_OUT_WORDS of the 5-cell spec).
# It holds on the unmutated tree: the width control runs the same script there.
prop_width() {
  T=$1
  rc=0; (cd "$T" && sh checks/check-abi-width.sh "$T/w") > "$T/width.log" 2>&1 || rc=$?
  grep -E '^FAIL width: header|^  PASS width: header' "$T/width.log" | sed 's/^ */  width: /' >> "$T/asserts.txt"
  [ $rc -eq 0 ] && return 0
  grep -Eq '^FAIL width: header ' "$T/width.log" && return 1
  return 2
}

# property (G2-14): a unit fixture passes under raco test in the tree. Fires when
# raco test fails and its output carries the fixture's pinned check message $3
# (KM-13 and KM-14, G2-DESIGN §6.4: their catchers are unit fixtures).
prop_unit() {
  T=$1 mod=$2 pat=$3
  log="$T/unit-$(basename "$mod" .rkt).log"
  [ -f "$log.rc" ] || { (cd "$T" && raco test "$mod") > "$log" 2>&1; echo $? > "$log.rc"; }
  [ "$(cat "$log.rc")" = 0 ] && return 0
  grep -Fq "$pat" "$log" && return 1
  return 2
}
prop_unit_km13() { prop_unit "$1" compiler/test-fixtures/tv-test.rkt 'KM-13: TV2 checks'; }
prop_unit_km14() { prop_unit "$1" compiler/test-fixtures/kir-verify-test.rkt "KM-14: or's dead arm is path-guarded"; }
# G2-15 (the type elaborator): KM-11 and KM-17/KM-18 by the kir-rules.rkt tests,
# KM-12 by the kir-verify-test wf fixture.
prop_unit_km11() { prop_unit "$1" compiler/kir-rules.rkt 'KM-11: enum'; }
prop_unit_km12() { prop_unit "$1" compiler/test-fixtures/kir-verify-test.rkt 'KM-12: none pins the payload'; }
prop_unit_km17() { prop_unit "$1" compiler/kir-rules.rkt 'KM-17: type'; }
prop_unit_km18() { prop_unit "$1" compiler/kir-rules.rkt 'KM-18: a text leaf in persistent state'; }
# G2-17 (bounded maps): KM-16 by the kir-verify-test capacity fixture.
prop_unit_km16() { prop_unit "$1" compiler/test-fixtures/kir-verify-test.rkt 'KM-16: an insert into a full map is refused'; }

# ---- trees ---------------------------------------------------------------------
make_tree() { # compiled modules go under $PLTCOMPILEDROOTS, never into the tree
  (cd "$1" && raco make compiler/compiler.rkt compiler/rollout-compiler.rkt checks/oracle.rkt \
     checks/mutant-build.rkt checks/check-emitter-purity.rkt checks/check-kir-lint.rkt) > "$1.make.log" 2>&1 || true
}
# An unpatched scratch copy of the base tree.
plain_tree() { rm -rf "$1"; cp -R "$W/base" "$1"; make_tree "$1"; }

# A scratch copy of the base tree with one patch applied (exactly one file changes).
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

# Evaluates the listed properties. $1 tree; then FIRE list, "--", HOLD list.
verdict() {
  id=$1 T=$2; shift 2
  mode=fire missed="" firedn=0 bad=""
  for p in "$@"; do
    [ "$p" = -- ] && { mode=hold; continue; }
    name=$p; args=""
    case "$p" in *:*) name=${p%%:*}; args=$(echo "${p#*:}" | tr ',' ' ');; esac
    # shellcheck disable=SC2086
    "prop_$name" "$T" $args; r=$?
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

# ---- one mutant / control ------------------------------------------------------
M1_FIRE="kernel erl golden_v1 golden_v2 golden_k2_v1 golden_k2_v2 a35 a51 dst_digest"
M1_HOLD="compile cmp_v1 replay_v1"

one() {
  id=$1
  case "$id" in
  base)
    T="$W/t-base"; plain_tree "$T"
    emit_cli "$T"; oracle_cli "$T"
    fail=0
    for p in compile golden_v1 golden_v2 golden_k2_v1 golden_k2_v2 cmp_v1 a35 a51 a66 a69 replay_v1 divergence dst_digest dst_runs unit_km13 unit_km14 unit_km11 unit_km12 unit_km17 unit_km18 unit_km16; do
      "prop_$p" "$T"; r=$?
      if [ $r = 0 ]; then echo "  holds   $p"; else echo "  BROKEN  $p on the unmutated tree (rc=$r)"; fail=1; fi
    done
    cat "$T/asserts.txt"
    # The bypass build and oracle equal the real compiler and the goldens.
    B="$W/t-bypass"; plain_tree "$B"
    emit_bypass "$B"; oracle_bypass "$B"
    for v in v1 v2; do
      m=ledger_ref; [ $v = v2 ] && m=ledger_ref_v2
      for f in kernel.c kir_abi.h $m.erl $m.rir; do
        if cmp -s "$T/a/$v/$f" "$B/a/$v/$f"; then echo "  same    bypass $v/$f = compiler $v/$f"
        else echo "  DIFFER  bypass $v/$f != compiler $v/$f"; fail=1; fi
      done
    done
    for v in v1 v2; do
      golden "$B" $v; r=$?
      if [ $r = 0 ]; then echo "  holds   bypass oracle $v = golden"; else echo "  BROKEN  bypass oracle $v vs golden (rc=$r)"; fail=1; fi
    done
    [ $fail = 0 ] && echo "PASS base" && return 0
    echo "FAIL base"; return 1;;
  M1|noop)
    patched_tree "$id" "$id.patch"; emit_cli "$T"; oracle_cli "$T"
    # shellcheck disable=SC2086
    verdict "$id" "$T" $M1_FIRE -- $M1_HOLD;;
  M2)
    patched_tree M2 M2.patch; emit_cli "$T"; oracle_cli "$T"
    verdict M2 "$T" kernel erl golden_v1 golden_v2 a66 a69 -- compile cmp_v1 replay_v1 a35 a51;;
  M3)
    patched_tree M3 M3.patch; emit_cli "$T"
    verdict M3 "$T" "compile:core,signed-range,\"deposit\"";;
  M4)
    patched_tree M4 M4.patch; emit_cli "$T"
    echo "  (M4 through the real CLI: rc v1=$(cat "$T/compile-v1.rc") v2=$(cat "$T/compile-v2.rc"); kir-verify rejects it, so it is built by mutant-build.rkt)"
    emit_bypass "$T"; oracle_bypass "$T"
    verdict M4 "$T" "compile:core,signed-range,\"deposit\"" kernel erl dst_runs:recovered_state golden_v1 golden_v2;;
  M5)
    patched_tree M5 M5.patch; emit_cli "$T"
    verdict M5 "$T" "compile:specialize,translation-validation,null";;
  M6)
    patched_tree M6 M6.patch; emit_cli "$T"
    verdict M6 "$T" "compile:specialize,residual-range,null";;
  M7)
    # Design §11.3 expected DST to catch M7 through the digest. Since G1-12 the
    # validator is lowered too, so `<` also makes kir_valid strict: DST stops at
    # step 0 on worker_frame, before any digest exists (pinned below).
    patched_tree M7 M7.patch; emit_cli "$T"; oracle_cli "$T"
    verdict M7 "$T" kernel cmp_v1 dst_runs:worker_frame -- erl compile golden_v1 golden_v2 replay_v1;;
  M8)
    patched_tree M8 M8.patch; emit_cli "$T"; oracle_cli "$T"
    verdict M8 "$T" erl replay_v1 divergence -- kernel compile golden_v1 cmp_v1;;
  M9)
    # Design §11.3: M9 is common mode, so TV is blind to it. Since G2-03
    # (G2-DESIGN §8 F8) eval-res (residual-eval.rkt) applies prims.rkt, so TV1 no
    # longer rejects M9 as it did while residual.rkt had its own `le`. The
    # real-CLI compile is a must-hold: it pins the single semantics (a private
    # `le` back in the residual evaluator makes TV1 fire and M9 NOT KILLED).
    # The listed catchers (the worker-vs-oracle cmp and the golden) run on the
    # bypass build against the real oracle.
    patched_tree M9 M9.patch; emit_cli "$T"
    emit_bypass "$T"; oracle_cli "$T"
    verdict M9 "$T" cmp_v1 golden_v1 -- compile;;
  M10)
    patched_tree M10 M10.patch; emit_cli "$T"; oracle_cli "$T"
    verdict M10 "$T" kernel erl golden_v1 golden_v2 dst_digest -- compile cmp_v1 replay_v1 a35 a51 a66 a69;;
  KM-13)
    # G2-14: TV2 back to range-ops '(add sub) (kir-tv); the tv-test KM-13 fixture fails.
    patched_tree KM-13 KM-13.patch
    verdict KM-13 "$T" unit_km13;;
  KM-14)
    # G2-14: `if` evaluates both arms strictly (kir-interp); the kir-verify KM-14 fixture fails.
    patched_tree KM-14 KM-14.patch
    verdict KM-14 "$T" unit_km14;;
  KM-11)
    # G2-15: enum codes in reverse declaration order (kir-rules enum-order); the erasure
    # stays a bijection, the codec differential in the kir-rules tests fails.
    patched_tree KM-11 KM-11.patch
    verdict KM-11 "$T" unit_km11;;
  KM-12)
    # G2-15: `none` leaves the payload off its canonical filler; the wf obligation fails.
    patched_tree KM-12 KM-12.patch
    verdict KM-12 "$T" unit_km12;;
  KM-17)
    # G2-15: the option/patch encoder leaves a nonzero inactive slot; kir-erase-check fails.
    patched_tree KM-17 KM-17.patch
    verdict KM-17 "$T" unit_km17;;
  KM-15)
    # G2-16: O/E words appended even when undeclared (kir-sig): one canonical word
    # after the tag, in the layout and in k-step alike, so the compile, the worker
    # against the (widened) oracle and the Erlang replay still pass; the ledger
    # goldens, the emitted artefacts and the abi-width header catch it.
    patched_tree KM-15 KM-15.patch; emit_cli "$T"; oracle_cli "$T"
    verdict KM-15 "$T" golden_v1 golden_v2 width kernel erl abi -- compile cmp_v1 replay_v1;;
  KM-18)
    # G2-15: a text leaf in persistent state is accepted; the KM-18 test fails.
    patched_tree KM-18 KM-18.patch
    verdict KM-18 "$T" unit_km18;;
  KM-16)
    # G2-17: a map insert falls back to slot 0 when full (kir-rules full-slot), so the
    # capacity obligation is gone; the kir-verify KM-16 fixture fails.
    patched_tree KM-16 KM-16.patch
    verdict KM-16 "$T" unit_km16;;
  alpha) control_alpha;;
  shape) control_shape;;
  determinism) control_determinism;;
  purity) control_static P1 check-emitter-purity.rkt "compiler" 'denied token "AccountArray"';;
  purity2) control_purity2;;
  lint) control_static L1 check-kir-lint.rkt "compiler/kir-interp.rkt" 'kir-lint: compiler/kir-interp.rkt:';;
  width) control_width;;
  *) echo "harness: unknown id $id"; exit 2;;
  esac
}

# ---- controls --------------------------------------------------------------------
# Alpha-rename (Critic S1): every signature, row and module name renamed; all
# artifacts equal modulo the renaming, kernel.c is name-free and the renaming
# reaches the ABI header (G1-14), and the compare is not vacuous (v2's output
# does not pass as v1's).
control_alpha() {
  C="$W/c-alpha"; rm -rf "$C"; mkdir -p "$C/out" "$C/v1" "$C/v2"
  cd "$W/base" || exit 2
  racket checks/mutant-build.rkt alpha-rename specs/ledger.json "$C/renamed.json" "$C/map" || { echo "FAIL alpha: rename"; return 1; }
  for v in v1 v2; do
    spec=specs/ledger.json; mod=ledger_ref; [ $v = v2 ] && spec=specs/ledger-v2.json && mod=ledger_ref_v2
    out=$(racket compiler/compiler.rkt --json --module $mod "$spec" "$C/$v" specs/ledger-policy.rkt 2>&1)
    [ "$out" = '{"ok":true}' ] || { echo "FAIL alpha: $spec does not compile: $out"; return 1; }
  done
  # The renamed module name is passed as --module (G2-09: no compiler default),
  # so it comes from the map, not from the compiler.
  ren=$(awk '$1=="ledger_ref"{print $2}' "$C/map")
  [ -n "$ren" ] || { echo "FAIL alpha: the map does not rename ledger_ref"; return 1; }
  out=$(racket compiler/compiler.rkt --json --module "$ren" "$C/renamed.json" "$C/out" specs/ledger-policy.rkt 2>&1)
  [ "$out" = '{"ok":true}' ] || { echo "FAIL alpha: renamed spec does not compile: $out"; return 1; }
  fail=0
  racket checks/mutant-build.rkt alpha-compare "$C/v1" "$C/out" "$C/map" || fail=1
  # Since G1-14 kernel.c is name-free (flat word arrays: w<k>/v<n> and the ABI
  # functions), so it must be byte-identical; the signature names reach the C
  # side only through kir_abi.h, which must change.
  if cmp -s "$C/v1/kernel.c" "$C/out/kernel.c"; then echo "  kernel.c byte-identical under renaming (name-free)"
  else echo "FAIL alpha: kernel.c changed under renaming (it must carry no signature name)"; fail=1; fi
  if cmp -s "$C/v1/kir_abi.h" "$C/out/kir_abi.h"; then echo "FAIL alpha: kir_abi.h did not change under renaming"; fail=1
  else echo "  kir_abi.h differs from the original only by renamed tokens ($(grep -c . "$C/map") names renamed)"; fi
  [ -f "$C/out/$ren.erl" ] || { echo "FAIL alpha: no $ren.erl"; fail=1; }
  if racket checks/mutant-build.rkt alpha-compare "$C/v2" "$C/out" "$C/map" > "$C/neg.log" 2>&1; then
    echo "FAIL alpha: the compare accepted v2's artifacts as v1's (vacuous)"; fail=1
  else echo "  negative: alpha-compare rejects v2's artifacts"; fi
  [ $fail = 0 ] && echo "PASS alpha" && return 0
  echo "FAIL alpha"; return 1
}

# Shape variants (Critic S1): 1 and 3 state fields, own guards: compile (TV1/TV2
# unsat), cc -Werror + UBSan driver = k-step corpus, erlc -Werror, Erlang replay.
# G2-15: and a typed spec (record, option, enum, patch, text, time leaves), whose
# compile also writes its erased spec, shape_typed.kir.json.
# G2-18 (G2-DESIGN §9 acceptance 5): 1k2 and 3k2, shapes 1 and 3 in the .k2 style
# of specs/ledger.k2.json (types, per-field len, an enum_open selector), run the
# same steps and compile to shape 1's and 3's kernel.c, kir_abi.h, .erl and .rir.
control_shape() {
  fail=0
  cd "$W/base" || exit 2
  for k in 1 3 typed 1k2 3k2; do
    C="$W/c-shape$k"; rm -rf "$C"; mkdir -p "$C/out"
    racket checks/mutant-build.rkt shape-spec $k "$C/spec.json" || { echo "FAIL shape$k: spec"; fail=1; continue; }
    case $k in 1|1k2) mod=shape_one;; 3|3k2) mod=shape_three;; typed) mod=shape_typed;; esac
    out=$(racket compiler/compiler.rkt --json --module $mod "$C/spec.json" "$C/out" specs/ledger-policy.rkt 2>&1)
    [ "$out" = '{"ok":true}' ] || { echo "FAIL shape$k: compile: $out"; fail=1; continue; }
    case $k in typed|1k2|3k2)
      [ -s "$C/out/$mod.kir.json" ] && echo "  shape$k: erased spec written ($mod.kir.json)" \
        || { echo "FAIL shape$k: no $mod.kir.json"; fail=1; };;
    esac
    case $k in 1k2|3k2)
      u="$W/c-shape${k%k2}/out" same=0
      for f in kernel.c kir_abi.h $mod.erl $mod.rir; do
        if [ -f "$u/$f" ] && cmp -s "$u/$f" "$C/out/$f"; then :; else echo "FAIL shape$k: $f differs from shape${k%k2}'s"; same=1; fail=1; fi
      done
      [ $same = 0 ] && echo "  shape$k: same kernel.c, kir_abi.h, $mod.erl and $mod.rir as shape${k%k2}";;
    esac
    tr -d ' \n' < "$C/out/evidence/obligations.json" | grep -Fq '"step":"unsat"' \
      && tr -d ' \n' < "$C/out/evidence/obligations.json" | grep -Fq '"valid":"unsat"' \
      || { echo "FAIL shape$k: obligations.json lacks TV1 unsat"; fail=1; }
    racket checks/mutant-build.rkt shape-driver "$C/spec.json" "$C/out" specs/ledger-policy.rkt || { echo "FAIL shape$k: driver"; fail=1; continue; }
    cc $(cflags_ubsan) -I"$C/out" "$C/out/driver.c" -o "$C/driver" > "$C/cc.log" 2>&1 \
      || { echo "FAIL shape$k: cc -Werror: $(head -5 "$C/cc.log")"; fail=1; continue; }
    rc=0; "$C/driver" < "$C/out/corpus-input" > "$C/got" 2> "$C/driver.err" || rc=$?
    if [ $rc -eq 0 ] && cmp -s "$C/out/corpus-expected" "$C/got"; then echo "  shape$k: C driver = k-step on $(wc -l < "$C/got" | tr -d ' ') frames"
    else echo "FAIL shape$k: C driver rc=$rc vs k-step: $(cmp "$C/out/corpus-expected" "$C/got" 2>&1)"; fail=1; fi
    erlc -Werror -o "$C/out" "$C/out/$mod.erl" > "$C/erlc.log" 2>&1 || { echo "FAIL shape$k: erlc -Werror: $(head -5 "$C/erlc.log")"; fail=1; continue; }
    r=$(MOD=$mod TERMS="$C/out/corpus.terms" erl -noshell -pa "$C/out" -eval '
{ok,Cases}=file:consult(os:getenv("TERMS")), M=list_to_atom(os:getenv("MOD")),
Bad=length([x||{Args,Exp}<-Cases,(catch apply(M,step,Args))=/=Exp]),
io:format("RESULT ~w ~w~n",[length(Cases),Bad]), halt().' 2>/dev/null | sed -n 's/^RESULT //p')
    case "$r" in
      [1-9]*" 0") echo "  shape$k: erlc -Werror; Erlang step = k-step on ${r% 0} valid frames";;
      *) echo "FAIL shape$k: Erlang replay (cases mismatches) = '$r'"; fail=1;;
    esac
  done
  [ $fail = 0 ] && echo "PASS shape" && return 0
  echo "FAIL shape"; return 1
}

files_of() { (cd "$1" && find . -type f ! -path ./evidence/tv-time.json | LC_ALL=C sort); }
same_tree() { # identical file sets and bytes, but evidence/tv-time.json
  [ "$(files_of "$1")" = "$(files_of "$2")" ] || return 1
  [ -n "$(files_of "$1")" ] || return 1
  for f in $(files_of "$1"); do cmp -s "$1/$f" "$2/$f" || return 1; done
  return 0
}

# Determinism: two compiles in ONE process are byte-identical; with the kir-pe
# hook that skips the per-call name-counter reset they must differ (control).
# check-ledger.sh's double compile runs separate processes, where the counter
# restarts anyway, so it cannot see this hook; this in-process compare can.
control_determinism() {
  C="$W/c-det"; rm -rf "$C"; mkdir -p "$C"
  cd "$W/base" || exit 2
  fail=0
  for spec in ledger ledger-v2; do
    racket checks/mutant-build.rkt compile-twice specs/$spec.json "$C/$spec-1" "$C/$spec-2" specs/ledger-policy.rkt \
      || { echo "FAIL determinism: compile-twice $spec"; fail=1; continue; }
    if same_tree "$C/$spec-1" "$C/$spec-2"; then echo "  $spec: two in-process compiles byte-identical ($(files_of "$C/$spec-1" | wc -l | tr -d ' ') artifacts)"
    else echo "FAIL determinism: $spec in-process compiles differ"; fail=1; fi
  done
  racket checks/mutant-build.rkt compile-twice specs/ledger.json "$C/k-1" "$C/k-2" specs/ledger-policy.rkt --keep-name-counter \
    || { echo "FAIL determinism: compile-twice --keep-name-counter"; fail=1; }
  if same_tree "$C/k-1" "$C/k-2"; then echo "FAIL determinism control: the compare did not see the name-counter hook"; fail=1
  else echo "  control: with --keep-name-counter the compare fails ($(for f in $(files_of "$C/k-1"); do cmp -s "$C/k-1/$f" "$C/k-2/$f" || printf '%s ' "$f"; done)differ)"; fi
  [ $fail = 0 ] && echo "PASS determinism" && return 0
  echo "FAIL determinism"; return 1
}

# Purity / lint: the check passes on the base tree and fails on the control patch.
# G2-08 (G2-DESIGN §8 F1): the spec-derived purity denylist, two halves.
#  1. P2.patch puts the Q-IR table name "accounts" (and the fixed token
#     "balances") into a non-test form of abi.rkt: purity must fail on the
#     derived token, which only the spec-derived list denies.
#  2. The shipped specs plus checks/purity-fixture-state.json (a K-IR spec with
#     a state field named `state`) must pass purity, and the PASS line must name
#     the fixture among the specs read and `state` among the reserved spec
#     names (so the fixture was read, and reserved rather than ignored).
control_purity2() {
  fail=0
  patched_tree P2 P2.patch
  rc=0; (cd "$T" && racket checks/check-emitter-purity.rkt compiler) > "$W/P2-mut.log" 2>&1 || rc=$?
  want='denied token "accounts" (a spec-declared name)'
  if [ $rc -eq 1 ] && grep -Fq "$want" "$W/P2-mut.log"; then echo "  P2: check-emitter-purity.rkt fails: $(grep -F "$want" "$W/P2-mut.log" | head -1)"
  else echo "FAIL P2: check-emitter-purity.rkt did not fail on the derived token (rc=$rc): $(head -3 "$W/P2-mut.log")"; fail=1; fi
  C="$W/c-purity2"; rm -rf "$C"; mkdir -p "$C/specs"
  cp "$W"/base/specs/*.json "$W/base/checks/purity-fixture-state.json" "$C/specs/" \
    || { echo "FAIL P2: cannot assemble the fixture specs directory"; return 1; }
  rc=0; (cd "$W/base" && racket checks/check-emitter-purity.rkt compiler "$C/specs") > "$C/state.log" 2>&1 || rc=$?
  if [ $rc -eq 0 ] && grep -Eq '^emitter-purity: PASS [0-9]+ modules: .* from (.* )?purity-fixture-state\.json( .*)?; reserved spec names not denied: (.* )?state( |$)' "$C/state.log"; then
    echo "  P2 (state fixture): $(tail -1 "$C/state.log" | sed 's/.*; denylist: /denylist: /')"
  else echo "FAIL P2: the \`state\` fixture spec tripped purity or was not read (rc=$rc): $(head -3 "$C/state.log")"; fail=1; fi
  [ $fail = 0 ] && echo "PASS P2" && return 0
  echo "FAIL P2"; return 1
}

control_static() { # $1 patch id, $2 checks/ script, $3 its argument, $4 expected stderr text
  fail=0
  if (cd "$W/base" && racket "checks/$2" "$3") > "$W/$1-base.log" 2>&1; then echo "  base: $(tail -1 "$W/$1-base.log")"
  else echo "FAIL $1: $2 fails on the base tree: $(head -3 "$W/$1-base.log")"; fail=1; fi
  patched_tree "$1" "$1.patch"
  rc=0; (cd "$T" && racket "checks/$2" "$3") > "$W/$1-mut.log" 2>&1 || rc=$?
  if [ $rc -eq 1 ] && grep -Fq "$4" "$W/$1-mut.log"; then echo "  $1: $2 fails: $(grep -F "$4" "$W/$1-mut.log" | head -1)"
  else echo "FAIL $1: $2 did not fail as expected (rc=$rc): $(head -3 "$W/$1-mut.log")"; fail=1; fi
  [ $fail = 0 ] && echo "PASS $1" && return 0
  echo "FAIL $1"; return 1
}

# Width (G1-14, Reuben 7.3): checks/check-abi-width.sh compiles a scratch 5-cell
# spec and runs the POSIX worker (oracle corpus), the Erlang module, the Solo5
# guest (solo5-mock.c) and DST from the unedited sources. Control of the control:
# W1.patch (a literal 4-cell frame width in platform_posix.c, applied to a copy
# of worker/ only) must make the POSIX worker fail the same 5-cell corpus.
control_width() {
  C="$W/c-width"; rm -rf "$C"; mkdir -p "$C"
  cd "$W/base" || exit 2
  fail=0
  sh checks/check-abi-width.sh "$C/run" || fail=1
  P="$C/w1"; mkdir -p "$P"; cp -R worker "$P/worker"
  target=$(sed -n 's|^+++ b/||p' "$SRC/checks/mutants/W1.patch")
  [ "$target" = worker/platform_posix.c ] || { echo "harness: W1.patch must patch worker/platform_posix.c only"; exit 2; }
  (cd "$P" && patch -p1 -s -F0 -N < "$SRC/checks/mutants/W1.patch") > "$C/w1.patch.log" 2>&1 \
    || { echo "harness: W1.patch does not apply exactly: $(cat "$C/w1.patch.log")"; exit 2; }
  changed=$(diff -rq worker "$P/worker")
  [ "$changed" = "Files worker/platform_posix.c and $P/worker/platform_posix.c differ" ] \
    || { echo "harness: W1.patch changed more than worker/platform_posix.c: $changed"; exit 2; }
  if [ -f "$C/run/o/oracle-input" ] && [ -f "$C/run/v1/kir_abi.h" ] \
     && cc $(cflags_ubsan) -I"$C/run/v1" -I"$P/worker" "$P/worker/worker_app.c" "$P/worker/platform_posix.c" \
          -o "$C/w1-posix" > "$C/w1-cc.log" 2>&1; then
    rc=0; "$C/w1-posix" < "$C/run/o/oracle-input" > "$C/w1-results" 2> /dev/null || rc=$?
    if [ $rc -eq 0 ] && cmp -s "$C/run/o/oracle-expected" "$C/w1-results"; then
      echo "FAIL W1: the 5-cell corpus passed with a literal 4-cell width (the width control is vacuous)"; fail=1
    else echo "  W1: a literal 4-cell width in platform_posix.c fails the 5-cell corpus (rc=$rc; $(cmp "$C/run/o/oracle-expected" "$C/w1-results" 2>&1 | head -1))"; fi
  else echo "FAIL W1: no 5-cell artifacts or the patched worker does not build: $(head -3 "$C/w1-cc.log" 2>/dev/null)"; fail=1; fi
  [ $fail = 0 ] && echo "PASS width" && return 0
  echo "FAIL width"; return 1
}

# ---- entry -------------------------------------------------------------------------
if [ "${1:-}" = --one ]; then
  [ -n "${W:-}" ] && [ -d "$W/base" ] || { echo "harness: --one runs only under the suite"; exit 2; }
  one "$2"
  exit $?
fi
[ $# -eq 0 ] || { echo "usage: sh checks/check-interp-mutants.sh"; exit 2; }

W=$(mktemp -d)
trap 'chmod -R u+w "$W" 2>/dev/null; rm -rf "$W"' EXIT
export W SRC
export PLTCOMPILEDROOTS="$W/zo:" PLTUSERHOME="$W/home"
sanitizers=address,undefined
case "$(uname -s):$(uname -r)" in Darwin:27.*) sanitizers=undefined;; esac
export sanitizers

mkdir -p "$W/base"
cp -R "$SRC/." "$W/base/"
chmod -R u+w "$W/base"
(cd "$W/base" && raco make compiler/compiler.rkt compiler/rollout-compiler.rkt checks/oracle.rkt \
   checks/mutant-build.rkt checks/check-emitter-purity.rkt checks/check-kir-lint.rkt) \
  || { echo "FAIL: raco make on the base tree"; exit 1; }

overall=0
summary=""
for id in base M1 M2 M3 M4 M5 M6 M7 M8 M9 M10 KM-13 KM-14 KM-11 KM-12 KM-17 KM-18 KM-16 KM-15 noop alpha shape determinism purity purity2 lint width; do
  echo "== $id"
  t0=$(date +%s)
  rc=0
  timeout "$PER_TIMEOUT" sh "$SRC/checks/check-interp-mutants.sh" --one "$id" > "$W/log-$id" 2>&1 || rc=$?
  cat "$W/log-$id"
  secs=$(( $(date +%s) - t0 ))
  case "$id:$rc" in
    noop:1)
      if grep -Fxq 'NOT KILLED noop (missed: kernel erl golden_v1 golden_v2 golden_k2_v1 golden_k2_v2 a35 a51 dst_digest; broken: none)' "$W/log-$id" \
         && grep -Fxq 'FIRED_COUNT 0' "$W/log-$id"; then line="ok    noop reported NOT KILLED, no catcher fired (control of the controls)"
      else line="FAIL  noop: NOT KILLED but some catcher fired or a must-hold broke"; overall=1; fi;;
    noop:*) line="FAIL  noop: expected NOT KILLED, rc=$rc"; overall=1;;
    *:0) line="ok    $id";;
    *:124) line="FAIL  $id: timed out after ${PER_TIMEOUT}s"; overall=1;;
    M*:1|KM-*:1) line="FAIL  $id: NOT KILLED"; overall=1;;
    *) line="FAIL  $id: rc=$rc"; overall=1;;
  esac
  echo "$line (${secs}s)"
  summary="$summary
$line (${secs}s)"
done
echo "== g1-mutants summary$summary"
if [ $overall -eq 0 ]; then echo "PASS g1-mutants: every mutant killed by every listed catcher; noop not killed; controls pass"
else echo "FAIL g1-mutants"; fi
exit $overall
