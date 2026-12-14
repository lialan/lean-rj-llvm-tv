#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Mutation regression suite (docs/regression.md). Run from any directory.
#
# It runs `rjdiff` on the fixtures, on mutated code objects (scripts/mutate.py) and on a source
# with an unsupported intrinsic, and checks the verdicts; it runs `rjtv prove --target` on every
# mutant (never VERIFIED) and `rjtv prove --asm` on mutated assembly files (never VERIFIED); it
# replays every counterexample with `--input` (the same difference).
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
prove_case() {
  local name="$1" tgt="$2" src="$3" kernel="$4" con="$5" want="$6"
  local opt=--target
  case "$tgt" in *.s) opt=--asm ;; esac
  "$rjtv" prove --source "$src" "$opt" "$tgt" --kernel "$kernel" --contract "$con" \
    --out "$tmp/prove_$name" >"$tmp/prove_$name.log" 2>&1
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

# 7. Replay every counterexample with --input.
for m in "${cex_cases[@]}"; do
  replay_case "$m"
done

if [ "$fails" != 0 ]; then
  echo "test_regress: $fails FAILED"
  exit 1
fi
echo "test_regress: all passed"
