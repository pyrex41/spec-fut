#!/bin/sh
# Width control (G1-14; G1-DAG G1-14 must-fail control, Reuben 7.3): a scratch
# 5-cell ledger spec with its own guards (checks/mutant-build.rkt width-spec) is
# compiled, and the POSIX worker, the Solo5 guest against checks/solo5-mock.c and
# the DST simulator are built from the UNEDITED worker/ and checks/ sources and
# run. Nothing in the platforms may assume 4 cells: they see only the generated
# kir_abi.h (compiler/abi.rkt).
#
#   sh checks/check-abi-width.sh <scratch-dir>     run from the source root
#
# Steps (each prints PASS or FAIL width: <step>; exit 0 only if all pass):
#   generator  width-spec 4 reproduces specs/ledger.json and ledger-v2.json
#              (but the module name), so width-spec 5 is the same ledger, wider
#   compile    v1 and v2 at 5 cells compile ({"ok":true}); the header says
#              ABI_IN_WORDS 14, ABI_OUT_WORDS 11 and has no NUM_ACCOUNTS
#   typed      (G2-15) v1 at 5 cells written with types compiles to the same
#              kernel.c, kir_abi.h, .erl and .rir as v1
#   k2         (G2-18) width-spec 4 v1k2/v2k2 reproduce specs/ledger.k2.json and
#              ledger-v2.k2.json, and v1 and v2 at 5 cells in that .k2 style
#              compile to the same kernel.c, kir_abi.h, .erl and .rir as v1, v2;
#              checks/oracle.rkt on the .k2-style v1 gives the same 5-cell corpus
#   posix      worker_app.c + platform_posix.c (cc -Werror, UBSan) answer the
#              5-cell oracle corpus (checks/oracle.rkt) exactly, exit 0
#   erlang     the 5-cell module compiles with erlc -Werror, abi() reports 5-word
#              state tuples, and ledger_wide:step replays the oracle terms
#   solo5      worker_app.c + platform_solo5.c (-ffreestanding) + solo5-mock.c,
#              probe frames from the unedited harness sidecar (kir_probe.h)
#   dst        platform_dst.c with the 5-cell v1 and v2 workers: 2000 schedules
# The source tree is never written; everything goes under <scratch-dir>.
set -u
C=${1:?usage: sh checks/check-abi-width.sh <scratch-dir>}
N=5
sanitizers=${sanitizers:-undefined}
mkdir -p "$C"
fail=0
ok() { echo "  PASS width: $1"; }
bad() { echo "FAIL width: $1"; fail=1; }
UBSAN="-std=c99 -Wall -Wextra -Werror -O2 -fsanitize=$sanitizers -fno-sanitize-recover=all -fno-omit-frame-pointer"

# generator: width-spec 4 = the shipped specs (JSON values; `module` ignored).
for v in v1 v2; do
  shipped=specs/ledger.json; [ $v = v2 ] && shipped=specs/ledger-v2.json
  racket checks/mutant-build.rkt width-spec 4 $v "$C/w4-$v.json" > "$C/gen4-$v.log" 2>&1 || { bad "generator $v: $(head -3 "$C/gen4-$v.log")"; continue; }
  if GEN="$C/w4-$v.json" SHIPPED="$shipped" racket -l racket/base -l json -e '
(define (load p) (hash-remove (call-with-input-file p read-json) (quote module)))
(exit (if (equal? (load (getenv "GEN")) (load (getenv "SHIPPED"))) 0 1))'
  then ok "generator: width-spec 4 $v = $shipped"; else bad "generator: width-spec 4 $v differs from $shipped"; fi
done

# k2 generator (G2-18): width-spec 4 in the .k2 style = the shipped .k2 specs.
for v in v1k2 v2k2; do
  shipped=specs/ledger.k2.json; [ $v = v2k2 ] && shipped=specs/ledger-v2.k2.json
  racket checks/mutant-build.rkt width-spec 4 $v "$C/w4-$v.json" > "$C/gen4-$v.log" 2>&1 || { bad "generator $v: $(head -3 "$C/gen4-$v.log")"; continue; }
  if GEN="$C/w4-$v.json" SHIPPED="$shipped" racket -l racket/base -l json -e '
(define (load p) (hash-remove (call-with-input-file p read-json) (quote module)))
(exit (if (equal? (load (getenv "GEN")) (load (getenv "SHIPPED"))) 0 1))'
  then ok "generator: width-spec 4 $v = $shipped"; else bad "generator: width-spec 4 $v differs from $shipped"; fi
done

# compile
for v in v1 v2; do
  racket checks/mutant-build.rkt width-spec $N $v "$C/spec-$v.json" > "$C/gen-$v.log" 2>&1 || { bad "spec $v: $(head -3 "$C/gen-$v.log")"; continue; }
  mkdir -p "$C/$v"
  mod=ledger_wide; [ $v = v2 ] && mod=ledger_wide_v2
  out=$(racket compiler/compiler.rkt --json --module $mod "$C/spec-$v.json" "$C/$v" specs/ledger-policy.rkt 2>&1)
  if [ "$out" = '{"ok":true}' ]; then ok "compile $v ($N cells)"; else bad "compile $v: $out"; fi
done
# typed (G2-15): the same v1 at N cells written with types (int and bool fields, an
# enum_open selector) elaborates to byte-identical artefacts, so every platform run
# below is also the typed spec's.
racket checks/mutant-build.rkt width-spec $N v1t "$C/spec-v1t.json" > "$C/gen-v1t.log" 2>&1 || bad "spec v1t: $(head -3 "$C/gen-v1t.log")"
mkdir -p "$C/v1t"
out=$(racket compiler/compiler.rkt --json --module ledger_wide "$C/spec-v1t.json" "$C/v1t" specs/ledger-policy.rkt 2>&1)
if [ "$out" = '{"ok":true}' ]; then
  same=0
  for f in kernel.c kir_abi.h ledger_wide.erl ledger_wide.rir; do cmp -s "$C/v1/$f" "$C/v1t/$f" || { bad "typed: $f differs from the untyped $N-cell compile"; same=1; }; done
  [ -s "$C/v1t/ledger_wide.kir.json" ] || { bad "typed: no ledger_wide.kir.json"; same=1; }
  if [ $same = 0 ]; then ok "typed: the typed $N-cell spec compiles to the same kernel.c, kir_abi.h, .erl and .rir"; fi
else bad "compile v1t: $out"; fi
# k2 (G2-18): v1 and v2 at N cells in the .k2 style (types, per-field len, an
# enum_open selector) compile to the untyped compile's artefacts, byte for byte.
for v in v1 v2; do
  mod=ledger_wide; [ $v = v2 ] && mod=ledger_wide_v2
  racket checks/mutant-build.rkt width-spec $N ${v}k2 "$C/spec-${v}k2.json" > "$C/gen-${v}k2.log" 2>&1 || { bad "spec ${v}k2: $(head -3 "$C/gen-${v}k2.log")"; continue; }
  mkdir -p "$C/${v}k2"
  out=$(racket compiler/compiler.rkt --json --module $mod "$C/spec-${v}k2.json" "$C/${v}k2" specs/ledger-policy.rkt 2>&1)
  if [ "$out" = '{"ok":true}' ]; then
    same=0
    for f in kernel.c kir_abi.h $mod.erl $mod.rir; do cmp -s "$C/$v/$f" "$C/${v}k2/$f" || { bad "k2: ${v}k2 $f differs from the untyped $N-cell compile"; same=1; }; done
    [ -s "$C/${v}k2/$mod.kir.json" ] || { bad "k2: no $mod.kir.json"; same=1; }
    if [ $same = 0 ]; then ok "k2: the .k2-style $N-cell $v spec compiles to the same kernel.c, kir_abi.h, .erl and .rir"; fi
  else bad "compile ${v}k2: $out"; fi
done
h="$C/v1/kir_abi.h"
if [ -f "$h" ] && grep -Fxq "#define ABI_IN_WORDS $((2*N+4))" "$h" && grep -Fxq "#define ABI_OUT_WORDS $((2*N+1))" "$h" \
   && ! grep -q NUM_ACCOUNTS "$h"; then ok "header: ABI_IN_WORDS $((2*N+4)), ABI_OUT_WORDS $((2*N+1)), no NUM_ACCOUNTS"
else bad "header $h: $(grep -E 'ABI_(IN|OUT)_WORDS|NUM_ACCOUNTS' "$h" 2>&1 | tr '\n' ' ')"; fi
racket compiler/rollout-compiler.rkt "$C/v1" > "$C/rollout.log" 2>&1 || bad "rollout.h: $(head -3 "$C/rollout.log")"

# posix: the 5-cell oracle corpus through the unedited POSIX platform.
mkdir -p "$C/o"
racket checks/oracle.rkt "$C/spec-v1.json" "$C/o" > "$C/oracle.log" 2>&1 || bad "oracle: $(head -3 "$C/oracle.log")"
# k2 (G2-18): the oracle reads n from the signature, so the .k2-style 5-cell v1
# spec gives the same three corpus files as the untyped one.
mkdir -p "$C/ok2"
if racket checks/oracle.rkt "$C/spec-v1k2.json" "$C/ok2" > "$C/oracle-k2.log" 2>&1 \
   && cmp -s "$C/o/oracle-input" "$C/ok2/oracle-input" && cmp -s "$C/o/oracle-expected" "$C/ok2/oracle-expected" \
   && cmp -s "$C/o/oracle.terms" "$C/ok2/oracle.terms"; then ok "k2: the $N-cell .k2-style oracle corpus = the untyped one"
else bad "k2 oracle: the $N-cell .k2-style corpus differs or failed: $(head -3 "$C/oracle-k2.log")"; fi
if cc $UBSAN -I"$C/v1" -Iworker worker/worker_app.c worker/platform_posix.c -o "$C/posix" > "$C/posix-cc.log" 2>&1; then
  rc=0; "$C/posix" < "$C/o/oracle-input" > "$C/posix-results" 2> "$C/posix.err" || rc=$?
  if [ $rc -eq 0 ] && cmp -s "$C/o/oracle-expected" "$C/posix-results"; then
    ok "posix: $(wc -l < "$C/posix-results" | tr -d ' ') frames of $((2*N+4)) words = the $N-cell oracle"
  else bad "posix: rc=$rc $(cmp "$C/o/oracle-expected" "$C/posix-results" 2>&1 | head -1)"; fi
else bad "posix cc: $(head -5 "$C/posix-cc.log")"; fi

# erlang: erlc -Werror, abi/0, replay of the oracle terms.
if erlc -Werror -o "$C/v1" "$C/v1/ledger_wide.erl" > "$C/erlc.log" 2>&1; then
  r=$(TERMS="$C/o/oracle.terms" erl -noshell -pa "$C/v1" -eval '
#{in:=[Cells|_]}=ledger_wide:abi(),
{ok,Cases}=file:consult(os:getenv("TERMS")),
Bad=length([x||{B,F,E,From,To,A,Exp}<-Cases,(catch ledger_wide:step(B,F,E,From,To,A))=/=Exp]),
io:format("RESULT ~w ~w ~w~n",[Cells,length(Cases),Bad]), halt().' 2>&1 | sed -n 's/^RESULT //p')
  if [ "$r" = "$N 10000 0" ]; then ok "erlang: abi() cells $N; ledger_wide:step replays 10000 oracle terms"
  else bad "erlang: (cells cases mismatches) = '$r'"; fi
else bad "erlc -Werror: $(head -5 "$C/erlc.log")"; fi

# solo5: the guest against the mock, unedited sources; kir_probe.h from the
# 5-cell spec and the unedited harness sidecar (its probe is sparse, by leaf
# name, so it gives 14- and 11-word frames here; G2-12).
if racket compiler/harness-gen.rkt "$C/spec-v1.json" specs/ledger.harness.json "$C/harness" > "$C/solo5-cc.log" 2>&1 \
   && cc -std=c99 -Wall -Wextra -Werror -ffreestanding -I"$C/v1" -Iworker -c worker/worker_app.c -o "$C/s-worker.o" >> "$C/solo5-cc.log" 2>&1 \
   && cc -std=c99 -Wall -Wextra -Werror -ffreestanding -DLEDGER_SOLO5_BLOCK -I"$C/v1" -Iworker -c worker/platform_solo5.c -o "$C/s-solo5.o" >> "$C/solo5-cc.log" 2>&1 \
   && cc -std=c99 -Wall -Wextra -Werror -I"$C/v1" -I"$C/harness" -Iworker checks/solo5-mock.c "$C/s-worker.o" "$C/s-solo5.o" -o "$C/mock" >> "$C/solo5-cc.log" 2>&1; then
  if r=$("$C/mock" 2>&1); then ok "solo5: $r"; else bad "solo5 mock: $r"; fi
else bad "solo5 cc: $(head -5 "$C/solo5-cc.log")"; fi

# dst: v1 active, v2 candidate, both 5 cells; kir_dst.h from the 5-cell spec and
# the unedited harness sidecar (its {"len": ...} moduli follow the width).
if racket compiler/harness-gen.rkt "$C/spec-v1.json" specs/ledger.harness.json "$C/harness" > "$C/dst-cc.log" 2>&1 \
   && cc -std=c99 -Wall -Wextra -Werror -O2 -Dworker_app=worker_app_v2 -Dstep=step_v2 -I"$C/v2" -Iworker \
     -fsanitize="$sanitizers" -fno-sanitize-recover=all -fno-omit-frame-pointer -c worker/worker_app.c -o "$C/v2.o" >> "$C/dst-cc.log" 2>&1 \
   && cc $UBSAN -I"$C/v1" -I"$C/harness" -Iworker worker/worker_app.c worker/platform_dst.c "$C/v2.o" -o "$C/dst" >> "$C/dst-cc.log" 2>&1; then
  rc=0; "$C/dst" --digest --seed 1 --runs 2000 > "$C/dst.out" 2>&1 || rc=$?
  if [ $rc -eq 0 ] && grep -Eqx 'PASS 2000 deterministic schedules' "$C/dst.out"; then ok "dst: $(tr '\n' ' ' < "$C/dst.out")"
  else bad "dst: rc=$rc $(head -2 "$C/dst.out" | tr '\n' ' ')"; fi
else bad "dst cc: $(head -5 "$C/dst-cc.log")"; fi

[ $fail = 0 ] && echo "PASS width: $N cells through posix, erlang, solo5-mock and dst with no source edits" && exit 0
echo "FAIL width"; exit 1
