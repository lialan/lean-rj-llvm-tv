#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Mutation regression suite (docs/regression.md). Run from any directory.
#
# It runs `rjdiff` on the fixtures, on mutated code objects (scripts/mutate.py) and on a source
# with an unsupported intrinsic, and checks the verdicts; it runs `rjtv prove --target` on every
# mutant (never VERIFIED) and `rjtv prove --asm` on mutated assembly files (never VERIFIED); it
# replays every counterexample with `--input` (the same difference).
# The `rjtv prove` cases run as parallel jobs: RJTV_TEST_JOBS at a time (default
# min(nproc / 2, RJTV_MEM_GB / 7), RJTV_MEM_GB default 35; scripts/test_jobs.sh). Their ok/FAIL
# lines come in the order of the cases, before the replays of step 7.
# The mutants are made in a temporary directory and removed at the end.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
export PATH="$HOME/.elan/bin:$PATH"

lake build rjdiff rjtv >/dev/null || { echo "FAIL: lake build rjdiff rjtv"; exit 1; }
rjdiff="$root/.lake/build/bin/rjdiff"
rjtv="$root/.lake/build/bin/rjtv"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fails=0
# job, job_join: the rjtv prove cases run as parallel jobs (RJTV_TEST_JOBS at a time).
. "$root/scripts/test_jobs.sh"
fill=fixtures/fill_i32
add3=fixtures/add3_i32

python3 scripts/mutate.py "$fill" "$tmp/m" >/dev/null || { echo "FAIL: mutate.py $fill"; exit 1; }
python3 scripts/mutate.py "$add3" "$tmp/m" >/dev/null || { echo "FAIL: mutate.py $add3"; exit 1; }
lshrc=fixtures/lshrc_i32
python3 scripts/mutate.py "$lshrc" "$tmp/m" >/dev/null || { echo "FAIL: mutate.py $lshrc"; exit 1; }

# jq-like access to result.json: jget <file> <python expression on r>
jget() {
  python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); print(eval(sys.argv[2]))' "$1" "$2"
}

fail() {
  echo "FAIL $1: $2"
  fails=$((fails + 1))
}

# A short description of the counterexample of a result.json.
cexline() {
  python3 - "$1" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
c = r.get("counterexample")
if not c:
    print(r["reason"]["kind"] + ": " + r["reason"]["detail"])
    sys.exit()
d = c.get("first_difference")
s = c.get("stray_writes") or []
parts = [f"trial {c['trial']}", c["kind"]]
if d:
    parts.append(f"first difference {d['buffer']}+{d['offset']} source {d['source_byte']} target {d['target_byte']}")
if s:
    parts.append(f"{c['stray_write_count']} stray write(s), first {s[0]['address']} ({s[0]['region']}) {s[0]['before']}->{s[0]['after']}")
parts.append("target " + c["target_end"])
print("; ".join(parts))
EOF
}

# The fields a replay must reproduce.
cexkey() {
  python3 - "$1" <<'EOF'
import json, sys
r = json.load(open(sys.argv[1]))
c = r["counterexample"]
print(json.dumps([c["kind"], c["target_end"], c["first_difference"], (c["stray_writes"] or [None])[0],
                  c["stray_write_count"], c["input"]], sort_keys=True))
EOF
}

# diff_case <name> <exit code> <reason kind> <source> <target> <kernel> <contract> [rjdiff args...]
# Runs rjdiff into $tmp/<name> and checks the exit code and the reason kind.
diff_case() {
  local name="$1" want="$2" kind="$3" src="$4" tgt="$5" kernel="$6" con="$7"
  shift 7
  local out="$tmp/$name"
  "$rjdiff" --source "$src" --target "$tgt" --kernel "$kernel" --contract "$con" --out "$out" \
    "$@" >"$tmp/$name.log" 2>&1
  local got=$?
  if grep -q "VERIFIED" "$tmp/$name.log"; then fail "$name" "rjdiff printed VERIFIED"; return 1; fi
  if [ "$got" != "$want" ]; then fail "$name" "exit $got, expected $want: $(head -n 1 "$tmp/$name.log")"; return 1; fi
  if [ ! -f "$out/result.json" ]; then fail "$name" "no result.json"; return 1; fi
  local k
  k="$(jget "$out/result.json" 'r["reason"]["kind"]')"
  if [ "$k" != "$kind" ]; then fail "$name" "reason kind $k, expected $kind"; return 1; fi
  echo "ok   $name (exit $got, $kind): $(cexline "$out/result.json")"
  return 0
}

# replay_case <name>: replays the counterexample of case <name> with --input.
replay_case() {
  local name="$1" out="$tmp/$1"
  local cmd
  cmd="$(jget "$out/result.json" 'r["replay"]')"
  # The recorded command starts with `lake exe rjdiff`; run the built binary with its arguments.
  local args="${cmd#lake exe rjdiff }"
  # shellcheck disable=SC2086
  "$rjdiff" $args >"$tmp/$name.replay.log" 2>&1
  local got=$?
  if [ "$got" != 1 ]; then fail "${name}_replay" "exit $got, expected 1: $(head -n 1 "$tmp/$name.replay.log")"; return; fi
  if [ "$(cexkey "$out/result.json")" != "$(cexkey "$out/replay/result.json")" ]; then
    fail "${name}_replay" "the replay gives another difference: $(cexline "$out/replay/result.json")"
    return
  fi
  echo "ok   ${name}_replay (exit 1): the same difference"
}

# prove_case <name> <target> <source> <kernel> <contract> <exit>: rjtv prove must exit with
# <exit> (0 VERIFIED, 1 COUNTEREXAMPLE, 2 UNKNOWN, 3 INVALID INPUT). A mutant that no
# hand-written certificate binds takes the generated path (`RjLLVMCli.Gen`); a failed analysis or
# join runs rjdiff, whose counterexample gives exit 1.
# A <target> that ends in .s is given as --asm (the pinned llvm-mc assembles it).
# prove_case starts the case as a job (job_join prints its result).
prove_case() {
  job "prove_$1" prove_case_run "$@"
}
prove_case_run() {
  local name="$1" tgt="$2" src="$3" kernel="$4" con="$5" want="$6" prof="${7:-}"
  local opt=--target
  case "$tgt" in *.s) opt=--asm ;; esac
  "$rjtv" prove --source "$src" "$opt" "$tgt" --kernel "$kernel" --contract "$con" \
    ${prof:+--profile "$prof"} --out "$tmp/prove_$name" >"$tmp/prove_$name.log" 2>&1
  local got=$?
  local msg
  msg="$(head -n 1 "$tmp/prove_$name.log")"
  if [ "$got" != "$want" ]; then
    fail "rjtv_prove_$name" "exit $got, expected $want: $msg"
    return
  fi
  if [ "$want" != 0 ] && grep -q "VERIFIED" "$tmp/prove_$name.log"; then
    fail "rjtv_prove_$name" "VERIFIED for a changed program: $msg"
    return
  fi
  echo "ok   rjtv_prove_$name (exit $got): $msg"
}

nocex="openObligation"
fc=contracts/fill32.json
ac=contracts/add3_32.json

# 1. The unmodified fixtures: no counterexample, UNKNOWN (a test is not a proof).
# add3_i32_O0 is the second compile configuration (llc -O0) of the same add3_i32 input.ll.
for k in fill_i32 add3_i32 add3_i32_O0; do
  con=$fc; kn=$k
  case "$k" in add3_i32*) con=$ac; kn=add3_i32 ;; esac
  if diff_case "orig_$k" 2 "$nocex" "fixtures/$k/input.ll" "fixtures/$k/kernel.hsaco" "$kn" "$con"; then
    d="$(jget "$tmp/orig_$k/result.json" 'r["reason"]["detail"]')"
    case "$d" in *"a test is not a proof"*) ;; *) fail "orig_$k" "detail: $d" ;; esac
  fi
done

# A space before the argument list cannot hide the contradictory ABI hint.
sed '/call i32 @llvm.amdgcn.workitem.id.x/s/id.x()/id.x ()/' "$fill/input.raw.ll" >"$tmp/space.ll"
diff_case spaced_call 2 sourceUndefined "$tmp/space.ll" "$fill/kernel.hsaco" fill_i32 "$fc"
prove_case spaced_call "$fill/kernel.s" "$tmp/space.ll" fill_i32 "$fc" 2

# The dead add restricts the contract to value = 0. Only invalid trials disagree.
sed 's/store i32 %value/%dead = add nuw i32 %value, -1\n  store i32 0/' "$fill/input.ll" >"$tmp/pre.ll"
"$rjtv" contract --source "$tmp/pre.ll" --kernel fill_i32 >"$tmp/pre.json" || exit 1
if diff_case pre_trials 2 "$nocex" "$tmp/pre.ll" "$fill/kernel.hsaco" fill_i32 "$tmp/pre.json" --trials 2; then
  grep -q '1 compared, 1 skipped' "$tmp/pre_trials.log" || fail pre_trials "expected only value = 0"
fi
python3 -c 'import json; print(json.dumps({"buffers":[{"name":"out","address":"0x1000000",
  "bytes":"ff"*128,"size":128}],"scalars":[{"name":"value","type":"i32","value":"0xffffffff"}]}))' >"$tmp/bad_pre.json"
diff_case pre_input 3 contractUnsat "$tmp/pre.ll" "$fill/kernel.hsaco" fill_i32 "$tmp/pre.json" --input "$tmp/bad_pre.json"
diff_case pre_missing 3 mismatch "$tmp/pre.ll" "$fill/kernel.hsaco" fill_i32 "$fc"
prove_case pre_trials "$fill/kernel.hsaco" "$tmp/pre.ll" fill_i32 "$tmp/pre.json" 2

# Only the last work-item overflows. Duplicate buffer names used to give the two
# interpreters different initial bytes even for this unmodified fixture.
nsw=fixtures/add_nsw_i32
"$rjtv" contract --source "$nsw/input.ll" --kernel add_nsw_i32 >"$tmp/nsw.json" || exit 1
python3 - "$tmp" <<'EOF' || exit 1
import json, pathlib, sys

def save(name):
    (pathlib.Path(sys.argv[1]) / (name + ".json")).write_text(json.dumps(inp))

bufs = [dict(name=n, address=hex(0x1000000 + i * 0x20000), size=128, bytes="00"*128)
        for i, n in enumerate(["out", "a", "b"])]
inp = dict(buffers=bufs, scalars=[dict(name="s", type="i32", value="0")])
bufs[1]["bytes"] = "00"*124 + "ffffff7f"
save("last_ok")
one = dict(bufs[2], bytes="00"*124 + "01000000")
bufs.append(one)
save("duplicate")
bufs[2:] = [one]
save("last_overflow")
EOF
nsw_args=("$nsw/input.ll" "$nsw/kernel.hsaco" add_nsw_i32 "$tmp/nsw.json")
diff_case last_ok 2 "$nocex" "${nsw_args[@]}" --input "$tmp/last_ok.json"
diff_case last_overflow 3 contractUnsat "${nsw_args[@]}" --input "$tmp/last_overflow.json"
diff_case duplicate 3 contractUnsat "${nsw_args[@]}" --input "$tmp/duplicate.json"

# The value matches, but the machine still reads the unused fourth parameter.
sed '/%pc =/d; /%vc =/d; /%y =/d; s/store i32 %y/store i32 %x/' "$add3/input.ll" >"$tmp/unused.ll"
sed 's/v_add3_u32 v1, v2, v1, v3/v_add_nc_u32_e32 v1, v2, v1/' "$add3/kernel.s" >"$tmp/unused.s"
"$rjtv" contract --source "$tmp/unused.ll" --kernel add3_i32 >"$tmp/unused.json" || exit 1
prove_case unused_load "$tmp/unused.s" "$tmp/unused.ll" add3_i32 "$tmp/unused.json" 2

# 2. The fill_i32 mutants.
cex_cases=()
fm() { # fm <mutant> <exit> <kind> [args...]
  local m="$1" want="$2" kind="$3"
  shift 3
  if diff_case "$m" "$want" "$kind" "$fill/input.ll" "$tmp/m/$m.hsaco" fill_i32 "$fc" "$@" &&
      [ "$want" = 1 ]; then
    cex_cases+=("$m")
  fi
}
fm store_off4 1 counterexample
fm last_lane 1 counterexample
fm kernarg_off 1 counterexample
fm no_endpgm 2 unsupportedTarget
fm no_endpgm_loop 2 resourceLimit
fm no_store 1 counterexample
fm bad_opcode 2 unsupportedTarget

# The store_off4 counterexample writes the 4 bytes after the buffer.
if [ -f "$tmp/store_off4/result.json" ]; then
  r="$(jget "$tmp/store_off4/result.json" 'r["counterexample"]["kind"], r["counterexample"]["stray_write_count"], r["counterexample"]["stray_writes"][0]["region"]')"
  [ "$r" = "('safety', 4, 'guard after out, out+128')" ] || fail store_off4 "the safety failure is not the 4 bytes after out: $r"
fi
# The last_lane difference is in lane 31's slot (bytes 124..127).
if [ -f "$tmp/last_lane/result.json" ]; then
  o="$(jget "$tmp/last_lane/result.json" 'r["counterexample"]["first_difference"]["offset"]')"
  [ "$o" -ge 124 ] 2>/dev/null || fail last_lane "the first difference is at byte $o, not in lane 31's slot"
fi

# no_store with two trials: trial 0 (all zero) and trial 1 (all ones) have the initial output
# equal to the stored value; each trial passes, and the verdict is still not VERIFIED.
if diff_case no_store_2trials 2 "$nocex" "$fill/input.ll" "$tmp/m/no_store.hsaco" fill_i32 "$fc" --trials 2; then
  r="$(jget "$tmp/no_store_2trials/result.json" '[t["outcome"] for t in r["trial_results"]]')"
  [ "$r" = "['no difference', 'no difference']" ] || fail no_store_2trials "trial outcomes $r"
fi

# The unmodified fill_i32 with too little fuel: out of fuel is UNKNOWN, never VERIFIED.
diff_case fuel_short 2 resourceLimit "$fill/input.ll" "$fill/kernel.hsaco" fill_i32 "$fc" --fuel 5

# 3a. A wrong opcode: v_ashrrev_i32 in place of v_lshrrev_b32 in lshrc_i32 (`lshr i32 %x, 5`).
# The unmodified kernel: no counterexample. The mutant: a counterexample.
diff_case orig_lshrc_i32 2 "$nocex" "$lshrc/input.ll" "$lshrc/kernel.hsaco" lshrc_i32 \
  contracts/lshrc_i32.json
if diff_case ashr_for_lshr 1 counterexample "$lshrc/input.ll" "$tmp/m/ashr_for_lshr.hsaco" \
    lshrc_i32 contracts/lshrc_i32.json; then
  cex_cases+=(ashr_for_lshr)
fi

# 3. The add3_i32 mutants.
if diff_case swap_src 1 counterexample "$add3/input.ll" "$tmp/m/swap_src.hsaco" add3_i32 "$ac"; then
  cex_cases+=(swap_src)
fi
diff_case swap_ok 2 "$nocex" "$add3/input.ll" "$tmp/m/swap_ok.hsaco" add3_i32 "$ac"

# swap_src with a = 0, b = 1, c = 2 in every lane: the source stores 3, the target 4.
python3 - "$tmp/abc.json" <<'EOF'
import json, sys
def words(v): return (v.to_bytes(4, "little") * 32).hex()
bufs = [("d", 0x1000000, 0), ("a", 0x1011000, 0), ("b", 0x1022000, 1), ("c", 0x1033000, 2)]
json.dump({"buffers": [{"name": n, "address": hex(a), "size": 128, "bytes": words(v)} for n, a, v in bufs],
           "scalars": []}, open(sys.argv[1], "w"))
EOF
if diff_case swap_src_abc 1 counterexample "$add3/input.ll" "$tmp/m/swap_src.hsaco" add3_i32 "$ac" --input "$tmp/abc.json"; then
  r="$(jget "$tmp/swap_src_abc/result.json" 'r["counterexample"]["first_difference"]["source_byte"], r["counterexample"]["first_difference"]["target_byte"]')"
  [ "$r" = "('0x03', '0x04')" ] || fail swap_src_abc "source/target bytes $r, expected 0x03/0x04"
fi
# The same input on the unmodified add3_i32: no difference.
diff_case orig_add3_abc 2 "$nocex" "$add3/input.ll" "$add3/kernel.hsaco" add3_i32 "$ac" --input "$tmp/abc.json"

# 3b. opt's raw output (input.raw.ll) gives "amdgpu-no-workitem-id-x" to a kernel that calls
# llvm.amdgcn.workitem.id.x: undefined behaviour (AMDGPUUsage). rjdiff must not report a
# counterexample from such a source: UNKNOWN (sourceUndefined), also for a wrong target.
diff_case raw_fill_ub 2 sourceUndefined "$fill/input.raw.ll" "$fill/kernel.hsaco" fill_i32 "$fc"
diff_case raw_add3_ub_mutant 2 sourceUndefined "$add3/input.raw.ll" "$tmp/m/swap_src.hsaco" add3_i32 "$ac"

# 4. A source with an unsupported intrinsic: UNKNOWN (unsupportedSource).
python3 - "$fill/input.ll" "$tmp/unsupported.ll" <<'EOF'
import sys
s = open(sys.argv[1]).read()
decl = "declare noundef range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x() #0"
call = "  %i = tail call i32 @llvm.amdgcn.workitem.id.x()\n"
assert decl in s and call in s
s = s.replace(decl, decl + "\n\ndeclare i64 @llvm.amdgcn.s.memtime()")
s = s.replace(call, "  %t = call i64 @llvm.amdgcn.s.memtime()\n" + call)
open(sys.argv[2], "w").write(s)
EOF
diff_case unsupported_intrinsic 2 unsupportedSource "$tmp/unsupported.ll" "$fill/kernel.hsaco" fill_i32 "$fc"

# 5. A recorded input that does not meet the contract (a misaligned buffer): INVALID INPUT.
python3 - "$tmp/misaligned.json" <<'EOF'
import json, sys
json.dump({"buffers": [{"name": "out", "address": "0x1000002", "size": 128, "bytes": "00" * 128}],
           "scalars": [{"name": "value", "type": "i32", "value": "0x1"}]}, open(sys.argv[1], "w"))
EOF
diff_case misaligned_input 3 contractUnsat "$fill/input.ll" "$fill/kernel.hsaco" fill_i32 "$fc" --input "$tmp/misaligned.json"

# 6. rjtv prove on every mutant. A wrong mutant is never VERIFIED: a COUNTEREXAMPLE where rjdiff
# finds one, else UNKNOWN. The equivalent mutant swap_ok (the operands of one add swapped) is
# VERIFIED by a generated certificate: about 25 GB and a few minutes; RJTV_REGRESS_NO_PROOF=1
# skips it.
for mw in store_off4:1 last_lane:1 kernarg_off:1 no_endpgm:2 no_endpgm_loop:2 no_store:1 bad_opcode:2; do
  prove_case "${mw%%:*}" "$tmp/m/${mw%%:*}.hsaco" "$fill/input.ll" fill_i32 "$fc" "${mw##*:}"
done
prove_case swap_src "$tmp/m/swap_src.hsaco" "$add3/input.ll" add3_i32 "$ac" 1
# the join of `lshr` (source) and `ashr` (machine) fails: rjdiff's counterexample, not VERIFIED
prove_case ashr_for_lshr "$tmp/m/ashr_for_lshr.hsaco" "$lshrc/input.ll" lshrc_i32 \
  contracts/lshrc_i32.json 1
if [ "${RJTV_REGRESS_NO_PROOF:-0}" != 1 ]; then
  prove_case swap_ok "$tmp/m/swap_ok.hsaco" "$add3/input.ll" add3_i32 "$ac" 0
fi

# 6b. rjtv prove --asm on mutated assembly files (one line of kernel.s changed). The certificate
# is about the words that llvm-mc gives: a wrong mutant is never VERIFIED. There is no code
# object, so rjdiff does not run: UNKNOWN. The equivalent mutant (the first two operands of
# v_add3_u32 swapped) is VERIFIED by a generated certificate (about 6 GB and one minute).
if python3 -I scripts/asm_words.py --asm "$fill/kernel.s" --kernel fill_i32 >/dev/null 2>&1; then
python3 - "$fill/kernel.s" "$add3/kernel.s" "$tmp/m" <<'EOF'
import sys
fill, add3, d = open(sys.argv[1]).read(), open(sys.argv[2]).read(), sys.argv[3]
def mut(src, name, old, new):
    assert src.count(old) == 1, (name, old)
    open(f"{d}/{name}.s", "w").write(src.replace(old, new, 1))
mut(fill, "asm_store_off4", "global_store_b32 v0, v1, s[0:1] scale_offset",
    "global_store_b32 v0, v1, s[0:1] offset:4 scale_offset")
mut(fill, "asm_kernarg_off", "s_load_b96 s[0:2], s[0:1], 0x0 nv", "s_load_b96 s[0:2], s[0:1], 0x4 nv")
mut(fill, "asm_no_store", "\tglobal_store_b32 v0, v1, s[0:1] scale_offset\n", "")
mut(fill, "asm_no_endpgm", "\ts_endpgm\n", "")
mut(fill, "asm_value_reg", "v_mov_b32_e32 v1, s2", "v_mov_b32_e32 v1, s1")
mut(add3, "asm_swap_src", "v_add3_u32 v1, v2, v1, v3", "v_add3_u32 v1, v2, v2, v3")
mut(add3, "asm_swap_ok", "v_add3_u32 v1, v2, v1, v3", "v_add3_u32 v1, v1, v2, v3")
EOF
for m in asm_store_off4 asm_kernarg_off asm_no_store asm_no_endpgm asm_value_reg; do
  prove_case "$m" "$tmp/m/$m.s" "$fill/input.ll" fill_i32 "$fc" 2
done
prove_case asm_swap_src "$tmp/m/asm_swap_src.s" "$add3/input.ll" add3_i32 "$ac" 2
if [ "${RJTV_REGRESS_NO_PROOF:-0}" != 1 ]; then
  prove_case asm_swap_ok "$tmp/m/asm_swap_ok.s" "$add3/input.ll" add3_i32 "$ac" 0
fi
elif [ "${RJTV_REGRESS_NO_PROOF:-0}" != 1 ]; then
  fail asm_mutants "no pinned llvm-mc (scripts/llvm-mc.pin; RJTV_LLVM_MC or LLVM_BIN)"
else
  echo "note: no pinned llvm-mc: the --asm mutants are skipped"
fi

# 6c. The kernel classes (docs/support.md): mutants of the control-flow fixtures (ifelse_i32,
# select_i32, uniform_i32, sum4_i32, sum_n_i32, prod_n_i32) and of the coverage fixtures, some with definedness
# obligations. Each mutant changes one line of kernel.s (a wrong opcode or constant, a swapped
# operand or branch, a wrong EXEC restore, a wrong scalar compare, a wrong branch target, a loop
# counter that does not decrease), one line of input.ll (a wrong constant, a swapped branch or select, another
# operation), or the contract (an obligation dropped, weakened or added). A mutant is never
# VERIFIED: with --asm there is no code object for rjdiff, so a wrong program is UNKNOWN (2); a
# contract that does not state exactly the source's obligations is INVALID INPUT (3). All the
# verdicts come before any Lean run.
if python3 -I scripts/asm_words.py --asm "$fill/kernel.s" --kernel fill_i32 >/dev/null 2>&1; then
cls="ifelse_i32 select_i32 uniform_i32 sum4_i32 sum_n_i32 prod_n_i32 add_nsw_i32 relu_i32 abs_i32 shlv_i32 minmax_i32 ordisj_i32 not_i32 lshrc_i32 sbfe_i32 smaska_i32 sshl_i32 smax_i32
bitop3_mux_i32 bitop3_mux_gisel_i32 bitop3_orand_i32 bitop3_orxor_i32 bitop3_andnot_i32 bitop3_shared_i32"
for k in $cls; do
  "$rjtv" contract --source "fixtures/$k/input.ll" --kernel "$k" >"$tmp/m/$k.json" 2>/dev/null ||
    fail "contract_$k" "rjtv contract failed"
done
python3 - "$tmp/m" <<'EOF2'
import json, sys
d = sys.argv[1]
def mut(k, name, old, new, file="kernel.s"):
    src = open(f"fixtures/{k}/{file}").read()
    assert src.count(old) == 1, (k, name, old)
    ext = "s" if file == "kernel.s" else "ll"
    open(f"{d}/{name}.{ext}", "w").write(src.replace(old, new, 1))
# kernel.s
mut("ifelse_i32", "cf_cmpx_gt", "v_cmpx_lt_u32_e32 15, v0", "v_cmpx_gt_u32_e32 15, v0")
mut("ifelse_i32", "cf_xor_const", "v_xor_b32_e32 v1, 7, v1", "v_xor_b32_e32 v1, 6, v1")
mut("ifelse_i32", "cf_restore_and", "s_or_b32 exec_lo, exec_lo, s0", "s_and_b32 exec_lo, exec_lo, s0")
mut("ifelse_i32", "cf_arm_buffer", "global_load_b32 v1, v0, s[2:3] scale_offset",
    "global_load_b32 v1, v0, s[6:7] scale_offset")
mut("select_i32", "sel_cnd_swap", "v_cndmask_b32_e32 v1, v0, v2, vcc_lo",
    "v_cndmask_b32_e32 v1, v2, v0, vcc_lo")
mut("select_i32", "sel_cmp_gt", "v_cmp_lt_i32_e32 vcc_lo, v1, v2", "v_cmp_gt_i32_e32 vcc_lo, v1, v2")
mut("uniform_i32", "uni_cmp_le", "s_cmp_lt_i32 s10, 1", "s_cmp_le_i32 s10, 1")
mut("uniform_i32", "uni_br_target", "s_cbranch_scc1 .LBB0_2", "s_cbranch_scc1 .LBB0_3")
mut("uniform_i32", "uni_br_scc0", "s_cbranch_scc1 .LBB0_2", "s_cbranch_scc0 .LBB0_2")
mut("sum4_i32", "sum4_cmp_one", "s_cmp_lg_u32 s2, 0", "s_cmp_lg_u32 s2, 1")
mut("sum4_i32", "sum4_counter_keep", "s_add_co_i32 s2, s2, -1", "s_add_co_i32 s2, s2, 0")
mut("sum4_i32", "sum4_counter_up", "s_add_co_i32 s2, s2, -1", "s_add_co_i32 s2, s2, 1")
mut("sum_n_i32", "sumn_cmp_one", "s_cmp_lg_u32 s0, 0", "s_cmp_lg_u32 s0, 1")
mut("sum_n_i32", "sumn_br_scc0", "s_cbranch_scc1 .LBB0_1", "s_cbranch_scc0 .LBB0_1")
mut("sum_n_i32", "sumn_counter_keep", "s_add_co_i32 s0, s0, -1", "s_add_co_i32 s0, s0, 0")
mut("sum_n_i32", "sumn_clamp", "s_max_i32 s0, s2, 1", "s_max_i32 s0, s2, 2")
mut("prod_n_i32", "prodn_cmp_eq", "s_cmp_lg_u32 s0, 0", "s_cmp_eq_u32 s0, 0")
mut("prod_n_i32", "prodn_counter_up", "s_add_co_i32 s0, s0, -1", "s_add_co_i32 s0, s0, 1")
mut("prod_n_i32", "prodn_xor_a", "v_xor_b32_e32 v1, v1, v3", "v_xor_b32_e32 v1, v1, v2")
mut("add_nsw_i32", "nsw_sub", "v_add_nc_u32_e32 v1, v2, v1", "v_sub_nc_u32_e32 v1, v2, v1")
mut("relu_i32", "relu_min", "v_max_i32_e32 v1, 0, v1", "v_min_i32_e32 v1, 0, v1")
mut("relu_i32", "relu_const", "v_max_i32_e32 v1, 0, v1", "v_max_i32_e32 v1, 1, v1")
mut("abs_i32", "abs_min", "v_max_i32_e32 v1, v2, v1", "v_min_i32_e32 v1, v2, v1")
mut("shlv_i32", "shlv_swap", "v_lshlrev_b32_e32 v1, v2, v1", "v_lshlrev_b32_e32 v1, v1, v2")
mut("minmax_i32", "minmax_maxmin", "v_minmax_u32 v1, v1, v2, s10", "v_maxmin_u32 v1, v1, v2, s10")
mut("ordisj_i32", "ordisj_and", "v_or_b32_e32 v1, v2, v1", "v_and_b32_e32 v1, v2, v1")
mut("not_i32", "not_mov", "v_not_b32_e32 v1, v1", "v_mov_b32_e32 v1, v1")
mut("lshrc_i32", "lshrc_const", "v_lshrrev_b32_e32 v1, 5, v1", "v_lshrrev_b32_e32 v1, 4, v1")
# v_bitop3_b32: a wrong truth table, swapped operands, a wrong literal operand
mut("bitop3_mux_i32", "b3_mux_table", "bitop3:0xe4", "bitop3:0xe5")
mut("bitop3_mux_i32", "b3_mux_swap", "v_bitop3_b32 v1, v1, v2, s10", "v_bitop3_b32 v1, v2, v1, s10")
mut("bitop3_mux_gisel_i32", "b3_muxg_table", "bitop3:0xd8", "bitop3:0xe4")
mut("bitop3_orand_i32", "b3_orand_table", "bitop3:0xc8", "bitop3:0xe8")
mut("bitop3_orxor_i32", "b3_orxor_lit", "v_bitop3_b32 v1, v2, 0xff, v1", "v_bitop3_b32 v1, v2, 0xfe, v1")
mut("bitop3_andnot_i32", "b3_andnot_swap", "v_bitop3_b32 v1, v2, v1, v2", "v_bitop3_b32 v1, v1, v2, v1")
mut("bitop3_shared_i32", "b3_shared_table", "bitop3:0x90", "bitop3:0x10")
# SALU on the scalar argument: a wrong field offset or width, a wrong mask, shift or constant
mut("sbfe_i32", "sbfe_offset", "s_bfe_u32 s0, s2, 0x80004", "s_bfe_u32 s0, s2, 0x80005")
mut("sbfe_i32", "sbfe_width", "s_bfe_u32 s0, s2, 0x80004", "s_bfe_u32 s0, s2, 0x70004")
mut("sbfe_i32", "sbfe_signed", "s_bfe_u32 s0, s2, 0x80004", "s_bfe_i32 s0, s2, 0x80004")
mut("sbfe_i32_gi", "sbfe_gi_width", "s_bfe_u32 s0, s2, 0x80004", "s_bfe_u32 s0, s2, 0x90004")
mut("smaska_i32", "smaska_mask", "s_and_b32 s0, s2, 0x1ffffff", "s_and_b32 s0, s2, 0xffffff")
mut("smaska_i32", "smaska_bfe_width", "s_and_b32 s0, s2, 0x1ffffff", "s_bfe_u32 s0, s2, 0x180000")
mut("smaska_i32", "smaska_bfe_offset", "s_and_b32 s0, s2, 0x1ffffff", "s_bfe_u32 s0, s2, 0x190001")
mut("smaska_i32", "smaska_or", "s_and_b32 s0, s2, 0x1ffffff", "s_or_b32 s0, s2, 0x1ffffff")
mut("sshl_i32", "sshl_amount", "s_lshl_b32 s0, s2, 2", "s_lshl_b32 s0, s2, 3")
mut("sshl_i32", "sshl_lshr", "s_lshl_b32 s0, s2, 2", "s_lshr_b32 s0, s2, 2")
mut("smax_i32", "smax_min", "s_max_i32 s0, s2, 3", "s_min_i32 s0, s2, 3")
mut("smax_i32", "smax_unsigned", "s_max_i32 s0, s2, 3", "s_max_u32 s0, s2, 3")
mut("smax_i32", "smax_const", "s_max_i32 s0, s2, 3", "s_max_i32 s0, s2, 4")
# input.ll
mut("ifelse_i32", "src_cf_const", "icmp samesign ult i32 %i, 16", "icmp samesign ult i32 %i, 17",
    "input.ll")
mut("ifelse_i32", "src_cf_swap", "br i1 %c, label %then, label %else",
    "br i1 %c, label %else, label %then", "input.ll")
mut("select_i32", "src_sel_swap", "select i1 %c, i32 %vb, i32 %i", "select i1 %c, i32 %i, i32 %vb",
    "input.ll")
mut("uniform_i32", "src_uni_cmp", "icmp sgt i32 %n, 0", "icmp sgt i32 %n, 1", "input.ll")
mut("sum4_i32", "src_sum4_trip", "icmp eq i32 %k1, 4", "icmp eq i32 %k1, 5", "input.ll")
mut("sum_n_i32", "src_sumn_clamp", "@llvm.smax.i32(i32 %n, i32 1)", "@llvm.smax.i32(i32 %n, i32 2)",
    "input.ll")
mut("prod_n_i32", "src_prodn_xor", "xor i32 %t, %vb", "xor i32 %t, %va", "input.ll")
mut("add_nsw_i32", "src_nsw_sub", "add nsw i32 %y, %x", "sub nsw i32 %y, %x", "input.ll")
mut("shlv_i32", "src_shlv_lshr", "shl i32 %x, %y", "lshr i32 %x, %y", "input.ll")
mut("ordisj_i32", "src_ordisj_xor", "or disjoint i32 %y, %x", "xor i32 %y, %x", "input.ll")
mut("minmax_i32", "src_minmax_umin", "@llvm.umax.i32(i32 %t, i32 %s)", "@llvm.umin.i32(i32 %t, i32 %s)",
    "input.ll")
mut("relu_i32", "src_relu_const", "@llvm.smax.i32(i32 %x, i32 0)", "@llvm.smax.i32(i32 %x, i32 1)",
    "input.ll")
mut("not_i32", "src_not_const", "xor i32 %x, -1", "xor i32 %x, -2", "input.ll")
mut("lshrc_i32", "src_lshrc_const", "lshr i32 %x, 5", "lshr i32 %x, 6", "input.ll")
mut("bitop3_orand_i32", "src_b3_orand_or", "and i32 %t, %s", "or i32 %t, %s", "input.ll")
mut("sbfe_i32", "src_sbfe_shift", "lshr i32 %s, 4", "lshr i32 %s, 5", "input.ll")
mut("sbfe_i32", "src_sbfe_mask", "and i32 %t, 255", "and i32 %t, 127", "input.ll")
mut("smaska_i32", "src_smaska_mask", "and i32 %s, 33554431", "and i32 %s, 16777215", "input.ll")
# contracts: the obligation dropped, weakened (nuw in place of nsw), doubled; an obligation on
# a kernel without one
for k in ["add_nsw_i32", "abs_i32", "shlv_i32", "ordisj_i32"]:
    c = json.load(open(f"{d}/{k}.json"))
    j = dict(c); j.pop("pre"); json.dump(j, open(f"{d}/con_{k}_dropped.json", "w"))
    j = json.loads(json.dumps(c)); j["pre"].append(j["pre"][0])
    json.dump(j, open(f"{d}/con_{k}_doubled.json", "w"))
c = json.load(open(f"{d}/add_nsw_i32.json"))
c["pre"][0]["lean"] = "(.bin (.add true false) (.buf 2) (.buf 1))"
json.dump(c, open(f"{d}/con_add_nsw_i32_weaker.json", "w"))
c = json.load(open(f"{d}/relu_i32.json"))
c["pre"] = json.load(open(f"{d}/add_nsw_i32.json"))["pre"]
json.dump(c, open(f"{d}/con_relu_i32_extra.json", "w"))
EOF2
# prove_case <name> <target> <source> <kernel> <contract> <exit>
for mk in cf_cmpx_gt:ifelse_i32 cf_xor_const:ifelse_i32 cf_restore_and:ifelse_i32 \
    cf_arm_buffer:ifelse_i32 sel_cnd_swap:select_i32 sel_cmp_gt:select_i32 \
    uni_cmp_le:uniform_i32 uni_br_target:uniform_i32 uni_br_scc0:uniform_i32 \
    sum4_cmp_one:sum4_i32 sum4_counter_keep:sum4_i32 sum4_counter_up:sum4_i32 \
    sumn_cmp_one:sum_n_i32 sumn_br_scc0:sum_n_i32 sumn_counter_keep:sum_n_i32 sumn_clamp:sum_n_i32 \
    prodn_cmp_eq:prod_n_i32 prodn_counter_up:prod_n_i32 prodn_xor_a:prod_n_i32 nsw_sub:add_nsw_i32 \
    relu_min:relu_i32 relu_const:relu_i32 abs_min:abs_i32 shlv_swap:shlv_i32 \
    minmax_maxmin:minmax_i32 ordisj_and:ordisj_i32 not_mov:not_i32 lshrc_const:lshrc_i32 \
    b3_mux_table:bitop3_mux_i32 b3_mux_swap:bitop3_mux_i32 b3_muxg_table:bitop3_mux_gisel_i32 \
    b3_orand_table:bitop3_orand_i32 b3_orxor_lit:bitop3_orxor_i32 \
    b3_andnot_swap:bitop3_andnot_i32 b3_shared_table:bitop3_shared_i32 \
    sbfe_offset:sbfe_i32 sbfe_width:sbfe_i32 sbfe_signed:sbfe_i32 smaska_mask:smaska_i32 \
    smaska_bfe_width:smaska_i32 smaska_bfe_offset:smaska_i32 smaska_or:smaska_i32 \
    sshl_amount:sshl_i32 sshl_lshr:sshl_i32 smax_min:smax_i32 smax_unsigned:smax_i32 \
    smax_const:smax_i32; do
  m="${mk%%:*}" k="${mk##*:}"
  prove_case "$m" "$tmp/m/$m.s" "fixtures/$k/input.ll" "$k" "$tmp/m/$k.json" 2
done
prove_case sbfe_gi_width "$tmp/m/sbfe_gi_width.s" fixtures/sbfe_i32_gi/input.ll sbfe_i32 \
  "$tmp/m/sbfe_i32.json" 2
for mk in src_cf_const:ifelse_i32 src_cf_swap:ifelse_i32 src_sel_swap:select_i32 \
    src_uni_cmp:uniform_i32 src_sum4_trip:sum4_i32 src_sumn_clamp:sum_n_i32 src_prodn_xor:prod_n_i32 \
    src_nsw_sub:add_nsw_i32 src_shlv_lshr:shlv_i32 src_ordisj_xor:ordisj_i32 \
    src_minmax_umin:minmax_i32 src_relu_const:relu_i32 src_not_const:not_i32 \
    src_lshrc_const:lshrc_i32 src_b3_orand_or:bitop3_orand_i32 src_sbfe_shift:sbfe_i32 \
    src_sbfe_mask:sbfe_i32 src_smaska_mask:smaska_i32; do
  m="${mk%%:*}" k="${mk##*:}"
  # The canonical contract of the mutated source (an INVALID INPUT would hide the check).
  "$rjtv" contract --source "$tmp/m/$m.ll" --kernel "$k" >"$tmp/m/$m.json" 2>/dev/null ||
    cp "$tmp/m/$k.json" "$tmp/m/$m.json"
  prove_case "$m" "fixtures/$k/kernel.s" "$tmp/m/$m.ll" "$k" "$tmp/m/$m.json" 2
done
for c in add_nsw_i32_dropped add_nsw_i32_doubled add_nsw_i32_weaker abs_i32_dropped \
    abs_i32_doubled shlv_i32_dropped shlv_i32_doubled ordisj_i32_dropped ordisj_i32_doubled \
    relu_i32_extra; do
  k="${c%_*}"
  prove_case "con_$c" "fixtures/$k/kernel.s" "fixtures/$k/input.ll" "$k" "$tmp/m/con_$c.json" 3
done
# Level 2 of the control-flow class: UNKNOWN for the unmodified fixtures (no level-2 claim).
for k in ifelse_i32 select_i32 uniform_i32 sum4_i32 sum_n_i32 prod_n_i32; do
  "$rjtv" prove --source "fixtures/$k/input.ll" --asm "fixtures/$k/kernel.s" --kernel "$k" \
    --contract "$tmp/m/$k.json" --out "$tmp/prove_cf_async_$k" --profile checked-async \
    >"$tmp/prove_cf_async_$k.log" 2>&1
  got=$?
  if [ "$got" = 2 ] && grep -q "no level-2" "$tmp/prove_cf_async_$k.log"; then
    echo "ok   rjtv_prove_cf_async_$k (exit 2): no level-2 claim"
  else
    fail "rjtv_prove_cf_async_$k" "exit $got: $(head -n 1 "$tmp/prove_cf_async_$k.log")"
  fi
done
elif [ "${RJTV_REGRESS_NO_PROOF:-0}" != 1 ]; then
  fail class_mutants "no pinned llvm-mc (scripts/llvm-mc.pin; RJTV_LLVM_MC or LLVM_BIN)"
fi

# 6d. Buffer resources (docs/support.md): mutants of the buffer fixtures. kernel.s: a wrong
# immediate offset, an SGPR offset, a wrong descriptor register or kernarg offset, the lane's
# VGPR offset replaced, idxen, a store at another offset or through the other resource, a load
# from the other resource; input.ll: a wrong voffset constant, store or load soffset; the
# contract: a changed descriptor field (num_records, stride, swizzle, OOB_SELECT, size, kind) or
# no descriptor. A mutant is never VERIFIED: UNKNOWN (2) or INVALID INPUT (3), before Lean. The
# unmodified bufslsr_i32 (lanes 28 to 31 read out of range: 0) from its code object: VERIFIED.
if python3 -I scripts/asm_words.py --asm "$fill/kernel.s" --kernel fill_i32 >/dev/null 2>&1; then
for k in bufld_i32 bufcopy_i32 bufslsr_i32; do
  "$rjtv" contract --source "fixtures/$k/input.ll" --kernel "$k" >"$tmp/m/$k.json" 2>/dev/null ||
    fail "contract_$k" "rjtv contract failed"
done
python3 - "$tmp/m" <<'EOF3'
import json, sys
d = sys.argv[1]
def mut(k, name, old, new, file="kernel.s"):
    src = open(f"fixtures/{k}/{file}").read()
    assert src.count(old) == 1, (k, name, old)
    ext = "s" if file == "kernel.s" else "ll"
    open(f"{d}/{name}.{ext}", "w").write(src.replace(old, new, 1))
L = "buffer_load_b32 v1, v1, s[4:7], null offen offset:16"
mut("bufslsr_i32", "buf_off20", L, "buffer_load_b32 v1, v1, s[4:7], null offen offset:20")
mut("bufslsr_i32", "buf_off0", L, "buffer_load_b32 v1, v1, s[4:7], null offen")
mut("bufslsr_i32", "buf_soff_s0", L, "buffer_load_b32 v1, v1, s[4:7], s0 offen offset:16")
mut("bufslsr_i32", "buf_rsrc_karg", L, "buffer_load_b32 v1, v1, s[0:3], null offen offset:16")
mut("bufslsr_i32", "buf_rsrc_off", "s_load_b128 s[4:7], s[0:1], 0x10 nv",
    "s_load_b128 s[4:7], s[0:1], 0x0 nv")
mut("bufslsr_i32", "buf_vaddr_lane", L, "buffer_load_b32 v1, v0, s[4:7], null offen offset:16")
mut("bufslsr_i32", "buf_idxen", L, "buffer_load_b32 v1, v1, s[4:7], null idxen offset:16")
S = "buffer_store_b32 v1, v0, s[4:7], null offen"
mut("bufcopy_i32", "bufst_off4", S, S + " offset:4")
mut("bufcopy_i32", "bufst_src", S, "buffer_store_b32 v1, v0, s[8:11], null offen")
mut("bufcopy_i32", "bufld_dst", "buffer_load_b32 v1, v0, s[8:11], null offen",
    "buffer_load_b32 v1, v0, s[4:7], null offen")
mut("bufslsr_i32", "src_buf_off20", "add nuw nsw i32 %off, 16", "add nuw nsw i32 %off, 20",
    "input.ll")
mut("bufcopy_i32", "src_bufst_soff4", "i32 %r, ptr addrspace(8) %dst, i32 %off, i32 0, i32 0)",
    "i32 %r, ptr addrspace(8) %dst, i32 %off, i32 4, i32 0)", "input.ll")
mut("bufld_i32", "src_buf_soff16", "(ptr addrspace(8) %rsrc, i32 %off, i32 0, i32 0)",
    "(ptr addrspace(8) %rsrc, i32 %off, i32 16, i32 0)", "input.ll")
base = json.load(open(f"{d}/bufslsr_i32.json"))
def con(name, f):
    j = json.loads(json.dumps(base))
    f([a for a in j["args"] if a["kind"] == "buffer_resource"][0])
    json.dump(j, open(f"{d}/{name}.json", "w"))
con("con_nr64", lambda a: a["descriptor"].__setitem__("num_records", 64))
con("con_nr0", lambda a: a["descriptor"].__setitem__("num_records", 0))
con("con_stride4", lambda a: a["descriptor"].__setitem__("stride", 4))
con("con_swz", lambda a: a["descriptor"].__setitem__("swizzle", True))
con("con_oob1", lambda a: a["descriptor"].__setitem__("oob_select", 1))
con("con_nodesc", lambda a: a.pop("descriptor"))
con("con_size64", lambda a: a.__setitem__("size_bytes", 64))
con("con_kind_global", lambda a: (a.pop("descriptor"), a.__setitem__("kind", "global_buffer")))
EOF3
for m in buf_off20 buf_off0 buf_soff_s0 buf_rsrc_karg buf_rsrc_off buf_vaddr_lane buf_idxen; do
  prove_case "$m" "$tmp/m/$m.s" fixtures/bufslsr_i32/input.ll bufslsr_i32 "$tmp/m/bufslsr_i32.json" 2
done
for m in bufst_off4 bufst_src bufld_dst; do
  prove_case "$m" "$tmp/m/$m.s" fixtures/bufcopy_i32/input.ll bufcopy_i32 "$tmp/m/bufcopy_i32.json" 2
done
for mk in src_buf_off20:bufslsr_i32 src_bufst_soff4:bufcopy_i32 src_buf_soff16:bufld_i32; do
  m="${mk%%:*}" k="${mk##*:}"
  "$rjtv" contract --source "$tmp/m/$m.ll" --kernel "$k" >"$tmp/m/$m.json" 2>/dev/null ||
    cp "$tmp/m/$k.json" "$tmp/m/$m.json"
  prove_case "$m" "fixtures/$k/kernel.s" "$tmp/m/$m.ll" "$k" "$tmp/m/$m.json" 2
done
for mw in con_nr64:2 con_nr0:3 con_stride4:2 con_swz:2 con_oob1:2 con_nodesc:3 con_size64:2 \
    con_kind_global:2; do
  m="${mw%%:*}"
  prove_case "$m" fixtures/bufslsr_i32/kernel.s fixtures/bufslsr_i32/input.ll bufslsr_i32 \
    "$tmp/m/$m.json" "${mw##*:}"
done
if [ "${RJTV_REGRESS_NO_PROOF:-0}" != 1 ]; then
  # Level 1 (checked-sync); the default profile checked-async is UNKNOWN for a buffer kernel.
  prove_bufslsr_hsaco() {
  if "$rjtv" prove --source fixtures/bufslsr_i32/input.ll --target fixtures/bufslsr_i32/kernel.hsaco \
      --kernel bufslsr_i32 --contract "$tmp/m/bufslsr_i32.json" --out "$tmp/prove_bufslsr_hsaco" \
      --profile checked-sync >"$tmp/prove_bufslsr_hsaco.log" 2>&1; then
    echo "ok   rjtv_prove_bufslsr_hsaco: $(head -n 1 "$tmp/prove_bufslsr_hsaco.log")"
  else
    fail rjtv_prove_bufslsr_hsaco "not VERIFIED: $(head -n 1 "$tmp/prove_bufslsr_hsaco.log")"
  fi
  }
  job prove_bufslsr_hsaco prove_bufslsr_hsaco
fi
elif [ "${RJTV_REGRESS_NO_PROOF:-0}" != 1 ]; then
  fail buffer_mutants "no pinned llvm-mc (scripts/llvm-mc.pin; RJTV_LLVM_MC or LLVM_BIN)"
fi

# 6e. VOPD (v_dual_*): mutants of the VOPD fixtures. kernel.s: the two halves exchange their
# operations (the destinations stay), the pair split into two instructions so that the Y half
# reads the X half's new value, a wrong destination, a wrong inline constant, a wrong BITOP2
# table, a wrong VOPD literal (both halves share it), a wrong SGPR source. None is VERIFIED: a
# wrong program is UNKNOWN (2), before Lean. slsr_nuwnsw (a buffer kernel) runs at level 1
# (checked-sync). With proofs: the pair with its halves exchanged whole (the same program: both
# halves read before either writes) and a form with the VOPD literal are VERIFIED.
if python3 -I scripts/asm_words.py --asm "$fill/kernel.s" --kernel fill_i32 >/dev/null 2>&1; then
for k in vopd_i32 vopd_bitop_i32_gisel vopd_lit_i32; do
  "$rjtv" contract --source "fixtures/$k/input.ll" --kernel "$k" >"$tmp/m/$k.json" 2>/dev/null ||
    fail "contract_$k" "rjtv contract failed"
done
python3 - "$tmp/m" <<'EOF4'
import sys
d = sys.argv[1]
def mut(k, name, pairs):
    src = open(f"fixtures/{k}/kernel.s").read()
    for old, new in pairs:
        assert src.count(old) == 1, (k, name, old)
        src = src.replace(old, new, 1)
    open(f"{d}/{name}.s", "w").write(src)
A = "v_dual_lshlrev_b32 v3, 3, v1 :: v_dual_min_i32 v4, v1, v2"
B = "v_dual_sub_nc_u32 v2, v3, v4 :: v_dual_max_i32 v1, v1, v2"
S = "v_dual_add_nc_u32 v2, 16, v1 :: v_dual_add_nc_u32 v3, 32, v1"
P = "v_dual_add_nc_u32 v1, s0, v1 :: v_dual_add_nc_u32 v2, s0, v2"
V = ".amdhsa_next_free_vgpr 3"
mut("vopd_i32", "vopd_swap_ops", [(A, "v_dual_lshlrev_b32 v4, 3, v1 :: v_dual_min_i32 v3, v1, v2")])
mut("vopd_i32", "vopd_y_new", [(B, "v_sub_nc_u32_e32 v2, v3, v4\n\tv_max_i32_e32 v1, v1, v2")])
mut("vopd_i32", "vopd_y_src", [(B, "v_dual_sub_nc_u32 v2, v3, v4 :: v_dual_max_i32 v1, v1, v3")])
mut("vopd_i32", "vopd_dst", [(A, "v_dual_lshlrev_b32 v3, 3, v1 :: v_dual_min_i32 v0, v1, v2")])
mut("vopd_i32", "vopd_const", [(A, "v_dual_lshlrev_b32 v3, 4, v1 :: v_dual_min_i32 v4, v1, v2")])
mut("vopd_bitop_i32_gisel", "vopd_table", [("bitop3:0x40", "bitop3:0x50")])
mut("slsr_nuwnsw", "vopd_slsr_const", [(S, "v_dual_add_nc_u32 v2, 20, v1 :: v_dual_add_nc_u32 v3, 32, v1")])
mut("slsr_nuwnsw", "vopd_slsr_swap_ok", [(S, "v_dual_add_nc_u32 v3, 32, v1 :: v_dual_add_nc_u32 v2, 16, v1")])
L = "v_dual_mov_b32 v3, {0} :: v_dual_add_nc_u32 v2, {0}, v2\n\tv_add_nc_u32_e32 v1, v3, v1"
mut("vopd_lit_i32", "vopd_lit_ok", [(P, L.format("0x12345")), (V, ".amdhsa_next_free_vgpr 4")])
mut("vopd_lit_i32", "vopd_lit_wrong", [(P, L.format("0x12346")), (V, ".amdhsa_next_free_vgpr 4")])
mut("vopd_lit_i32", "vopd_sgpr", [(P, "v_dual_add_nc_u32 v1, s1, v1 :: v_dual_add_nc_u32 v2, s0, v2")])
EOF4
for m in vopd_swap_ops vopd_y_new vopd_y_src vopd_dst vopd_const; do
  prove_case "$m" "$tmp/m/$m.s" fixtures/vopd_i32/input.ll vopd_i32 "$tmp/m/vopd_i32.json" 2
done
prove_case vopd_table "$tmp/m/vopd_table.s" fixtures/vopd_bitop_i32_gisel/input.ll vopd_bitop_i32_gisel \
  "$tmp/m/vopd_bitop_i32_gisel.json" 2
for m in vopd_lit_wrong vopd_sgpr; do
  prove_case "$m" "$tmp/m/$m.s" fixtures/vopd_lit_i32/input.ll vopd_lit_i32 "$tmp/m/vopd_lit_i32.json" 2
done
prove_case vopd_slsr_const "$tmp/m/vopd_slsr_const.s" fixtures/slsr_nuwnsw/input.ll slsr_nuwnsw \
  fixtures/slsr_nuwnsw/contract.json 2 checked-sync
if [ "${RJTV_REGRESS_NO_PROOF:-0}" != 1 ]; then
  prove_case vopd_lit_ok "$tmp/m/vopd_lit_ok.s" fixtures/vopd_lit_i32/input.ll vopd_lit_i32 \
    "$tmp/m/vopd_lit_i32.json" 0
  prove_case vopd_slsr_swap_ok "$tmp/m/vopd_slsr_swap_ok.s" fixtures/slsr_nuwnsw/input.ll slsr_nuwnsw \
    fixtures/slsr_nuwnsw/contract.json 0 checked-sync
fi
elif [ "${RJTV_REGRESS_NO_PROOF:-0}" != 1 ]; then
  fail vopd_mutants "no pinned llvm-mc (scripts/llvm-mc.pin; RJTV_LLVM_MC or LLVM_BIN)"
fi

# The results of the rjtv prove jobs.
job_join

# 7. Replay every counterexample with --input.
for m in "${cex_cases[@]}"; do
  replay_case "$m"
done

if [ "$fails" != 0 ]; then
  echo "test_regress: $fails FAILED"
  exit 1
fi
echo "test_regress: all passed"
