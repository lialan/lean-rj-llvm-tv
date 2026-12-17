#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Tests of the certificate tool `rjtv` (docs/certificates.md). Run from any directory.
#
# Each case runs `rjtv` and checks the exit code (0 VERIFIED, 1 COUNTEREXAMPLE, 2 UNKNOWN,
# 3 INVALID INPUT) and, where it matters, the reason kind in result.json.
#
# `rjtv prove` takes the machine code as `--asm kernel.s` (assembled by the pinned llvm-mc) or as
# `--target kernel.hsaco` (the words of the kernel symbol, read without proof). The certificate
# is a `StrictAsm` theorem about the instruction words (format 3).
#
# The cases that run Lean run as parallel jobs: RJTV_TEST_JOBS at a time (default
# min(nproc / 2, RJTV_MEM_GB / 7), RJTV_MEM_GB default 35; scripts/test_jobs.sh). Each job has
# its own log; the ok/FAIL lines come in the order of the cases.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
export PATH="$HOME/.elan/bin:$PATH"

# rjtv runs rjdiff for counterexamples: build both.
lake build rjtv rjdiff >/dev/null || { echo "FAIL: lake build rjtv rjdiff"; exit 1; }
rjtv="$root/.lake/build/bin/rjtv"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fails=0
# job, job_join: the cases with Lean run as parallel jobs (RJTV_TEST_JOBS at a time).
. "$root/scripts/test_jobs.sh"

# expect <name> <exit code> <reason kind or -> <out dir or -> <rjtv args...>
expect() {
  local name="$1" want="$2" kind="$3" out="$4"
  shift 4
  local log="$tmp/$name.log"
  "$rjtv" "$@" >"$log" 2>&1
  local got=$?
  local msg
  msg="$(head -n 1 "$log")"
  if [ "$got" != "$want" ]; then
    echo "FAIL $name: exit $got, expected $want: $msg"
    fails=$((fails + 1))
    return
  fi
  if [ "$kind" != "-" ] && [ "$out" != "-" ]; then
    if ! grep -q "\"kind\": \"$kind\"" "$out/result.json"; then
      echo "FAIL $name: result.json has no reason kind $kind"
      fails=$((fails + 1))
      return
    fi
  fi
  echo "ok   $name (exit $got): $msg"
}

fill=fixtures/fill_i32
add3=fixtures/add3_i32
# The pinned llvm-mc (scripts/llvm-mc.pin; RJTV_LLVM_MC or LLVM_BIN). Without it the --asm cases
# that assemble are skipped, and the proof cases fail.
if python3 -I scripts/asm_words.py --asm "$fill/kernel.s" --kernel fill_i32 >/dev/null 2>"$tmp/mc.log"; then
  have_mc=1
else
  have_mc=0
  echo "note: no pinned llvm-mc ($(head -n 1 "$tmp/mc.log")): the --asm cases are skipped"
fi
add3o0=fixtures/add3_i32_O0

# (a) A kernel that is not in the registry: the add3_fn code object has the symbol `add3`.
sed 's/"fill_i32"/"add3"/' contracts/fill32.json >"$tmp/add3fn.json"
expect a_not_in_registry 2 unsupportedSource "$tmp/a" prove \
  --source fixtures/add3_fn/input.ll --target fixtures/add3_fn/kernel.hsaco --kernel add3 \
  --contract "$tmp/add3fn.json" --out "$tmp/a"

# (b) A corrupted target: the first body word of the fill code object (file offset 0x51c, after
# the 7-word prologue at 0x500) becomes 0xbfff0000, which does not decode. No hand-written
# certificate binds the file, so rjtv generates one; the body analysis fails (UNKNOWN) and rjdiff
# finds no counterexample (the machine model cancels the wave).
cp "$fill/kernel.hsaco" "$tmp/bad.hsaco"
python3 - "$tmp/bad.hsaco" <<'EOF'
import sys
p = sys.argv[1]
d = bytearray(open(p, 'rb').read())
d[0x51c:0x520] = (0xbfff0000).to_bytes(4, "little")
open(p, 'wb').write(d)
EOF
expect b_corrupt_target 2 unsupportedTarget "$tmp/b" prove \
  --source "$fill/input.ll" --target "$tmp/bad.hsaco" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/b"

# (c) An empty contract.
echo '{}' >"$tmp/empty.json"
expect c_empty_contract 3 contractUnsat "$tmp/c" prove \
  --source "$fill/input.ll" --asm "$fill/kernel.s" --kernel fill_i32 \
  --contract "$tmp/empty.json" --out "$tmp/c"

# (d) A contract for another kernel.
expect d_wrong_kernel 3 mismatch "$tmp/d" prove \
  --source "$fill/input.ll" --asm "$fill/kernel.s" --kernel fill_i32 \
  --contract contracts/add3_32.json --out "$tmp/d"

# (l) The machine-code input (RjLLVMCli.Asm). Exactly one of --asm and --target.
expect l_both_inputs 3 - - prove --source "$fill/input.ll" --asm "$fill/kernel.s" \
  --target "$fill/kernel.hsaco" --kernel fill_i32 --contract contracts/fill32.json --out "$tmp/l1"
expect l_no_input 3 - - prove --source "$fill/input.ll" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/l2"
if [ "$have_mc" = 1 ]; then
# An assembly file without s_endpgm at the end of the kernel: not of the class (the common
# prologue, a body, s_endpgm). With --asm there is no code object, so rjdiff does not run: UNKNOWN.
python3 - "$fill/kernel.s" "$tmp/no_endpgm.s" <<'EOF'
import sys
s = open(sys.argv[1]).read()
assert s.count("\ts_endpgm\n") == 1
open(sys.argv[2], "w").write(s.replace("\ts_endpgm\n", "", 1))
EOF
expect l_asm_no_endpgm 2 unsupportedTarget "$tmp/l3" prove \
  --source "$fill/input.ll" --asm "$tmp/no_endpgm.s" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/l3"
# An assembly file that llvm-mc rejects: UNKNOWN unsupportedTarget, with the assembler's message.
printf 'fill_i32:\n\tnot_an_instruction v0\n' >"$tmp/bad.s"
expect l_asm_rejected 2 unsupportedTarget "$tmp/l4" prove \
  --source "$fill/input.ll" --asm "$tmp/bad.s" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/l4"
# The same kernel in kernel.s (llvm-mc) and in kernel.hsaco (the symbol's bytes): the same words.
words() { python3 -I scripts/asm_words.py "$@" | python3 -c 'import json,sys; print(json.load(sys.stdin)["words"])'; }
for fx in fill_i32:fill_i32 add3_i32:add3_i32 add3_i32_O0:add3_i32 xorsub_i32:xorsub_i32; do
  d="fixtures/${fx%%:*}"
  a="$(words --asm "$d/kernel.s" --kernel "${fx##*:}")"
  h="$(words --hsaco "$d/kernel.hsaco" --kernel "${fx##*:}")"
  if [ -n "$a" ] && [ "$a" = "$h" ]; then echo "ok   l_same_words_${fx%%:*}"
  else echo "FAIL l_same_words_${fx%%:*}: the words of kernel.s and kernel.hsaco differ"; fails=$((fails + 1)); fi
done
fi

# (h) The source gate (RjLLVMCli.Gate, docs/investigations/amdgpu-no-workitem-id-x.md): opt's raw
# output (input.raw.ll) gives "amdgpu-no-workitem-id-x" to kernels that call
# llvm.amdgcn.workitem.id.x, which AMDGPUUsage defines as undefined behaviour. The gate runs
# before the registry selection (fill_i32) and before the generation (xorsub_i32).
expect h_gate_registry 2 sourceUndefined "$tmp/h1" prove \
  --source "$fill/input.raw.ll" --target "$fill/kernel.hsaco" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/h1"
"$rjtv" contract --source fixtures/xorsub_i32/input.ll --kernel xorsub_i32 >"$tmp/xorsub.json" 2>/dev/null
expect h_gate_generated 2 sourceUndefined "$tmp/h2" prove \
  --source fixtures/xorsub_i32/input.raw.ll --target fixtures/xorsub_i32/kernel.hsaco \
  --kernel xorsub_i32 --contract "$tmp/xorsub.json" --out "$tmp/h2"
expect h_gate_gen 2 - - gen --source fixtures/xorsub_i32/input.raw.ll \
  --target fixtures/xorsub_i32/kernel.hsaco --kernel xorsub_i32 --out "$tmp/h3"
expect h_gate_contract 2 - - contract --source fixtures/xorsub_i32/input.raw.ll --kernel xorsub_i32
if ! grep -q 'amdgpu-no-workitem-id-x' "$tmp/h1/result.json"; then
  echo "FAIL h_gate_registry: result.json has no source_gate finding"; fails=$((fails + 1))
fi

# (i) Profiles (RjLLVMCli.Profile): an unknown profile is a usage error. A request for a profile is
# issued exactly or gives UNKNOWN; the source gate runs for every profile.
expect i_bad_profile 3 - - prove \
  --source "$fill/input.ll" --target "$fill/kernel.hsaco" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/i3" --profile strict
# prove does not issue legacy-sync: only replay and revalidate accept it, for old certificates.
expect i_legacy_refused 3 - - prove \
  --source "$fill/input.ll" --target "$fill/kernel.hsaco" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/i6" --profile legacy-sync
expect i_gate_checked_sync 2 sourceUndefined "$tmp/i4" prove \
  --source "$fill/input.raw.ll" --target "$fill/kernel.hsaco" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/i4" --profile checked-sync
expect i_gate_checked_async 2 sourceUndefined "$tmp/i5" prove \
  --source fixtures/xorsub_i32/input.raw.ll --target fixtures/xorsub_i32/kernel.hsaco \
  --kernel xorsub_i32 --contract "$tmp/xorsub.json" --out "$tmp/i5" --profile checked-async

# (k) Strict replay (docs/certificates.md, "replay --strict"). The certificate is the
# COUNTEREXAMPLE of a fill_i32 mutant that stores 4 bytes after the buffer (scripts/mutate.py
# store_off4): no Lean run is needed. Every check of `replay --strict` runs before Lean.
python3 scripts/mutate.py "$fill" "$tmp/m" >/dev/null || { echo "FAIL: mutate.py"; fails=$((fails + 1)); }
cx=(--source "$fill/input.ll" --target "$tmp/m/store_off4.hsaco")
expect k_cex_prove 1 counterexample "$tmp/k" prove "${cx[@]}" --kernel fill_i32 \
  --contract contracts/fill32.json --out "$tmp/k" --profile checked-sync
if ! grep -q '"witness_sha256"' "$tmp/k/result.json" || [ ! -f "$tmp/k/rjdiff/input.json" ]; then
  echo "FAIL k_cex_prove: the counterexample has no witness"; fails=$((fails + 1))
fi
if ! grep -q '"theorem_type": "StrictAsm (ll_source% userSource' "$tmp/k/result.json" \
    || ! grep -q '"format": 3' "$tmp/k/result.json"; then
  echo "FAIL k_cex_prove: result.json has no theorem type"; fails=$((fails + 1))
fi
expect k_strict_same 1 - - replay --strict --certificate "$tmp/k" "${cx[@]}"
grep -q "matches the recorded verdict" "$tmp/k_strict_same.log" ||
  { echo "FAIL k_strict_same: the verdict does not match"; fails=$((fails + 1)); }
# A changed code object: the given file differs from the copy, and a changed copy differs from
# its recorded sha256. Both are INVALID INPUT.
cp "$tmp/m/store_off4.hsaco" "$tmp/k_changed.hsaco"
printf '\x01' | dd of="$tmp/k_changed.hsaco" bs=1 seek=100 conv=notrunc 2>/dev/null
expect k_changed_target 3 - - replay --strict --certificate "$tmp/k" --source "$fill/input.ll" \
  --target "$tmp/k_changed.hsaco"
cp -r "$tmp/k" "$tmp/k2"
cp "$tmp/k_changed.hsaco" "$tmp/k2/kernel.hsaco"
expect k_changed_copy 3 - - replay --strict --certificate "$tmp/k2" --source "$fill/input.ll" \
  --target "$tmp/k_changed.hsaco"
grep -q "sha256 of the target" "$tmp/k_changed_copy.log" ||
  { echo "FAIL k_changed_copy: the reason is not the sha256"; fails=$((fails + 1)); }
# The certificate is about --target kernel.hsaco: replay with --asm is INVALID INPUT.
expect k_wrong_origin 3 - - replay --strict --certificate "$tmp/k" --source "$fill/input.ll" \
  --asm "$fill/kernel.s"
# A weakened theorem type: the recorded type and profile say legacy-sync (MODEL_ONLY) instead of
# checked-sync; or only the type is weakened.
kedit() { # kedit <dir> <python statement on r>
  python3 - "$1/result.json" "$2" <<'EOF2'
import json, sys
p = sys.argv[1]
r = json.load(open(p))
exec(sys.argv[2])
json.dump(r, open(p, "w"), indent=2)
EOF2
}
cp -r "$tmp/k" "$tmp/k_version"
kedit "$tmp/k_version" 'r["environment"]["model"]["claim_version"] = 4'
expect k_version 3 - - replay --strict --certificate "$tmp/k_version" "${cx[@]}"
cp -r "$tmp/k" "$tmp/k_scope"
kedit "$tmp/k_scope" 'r["entry_assumption"] = None'
expect k_scope 3 - - replay --strict --certificate "$tmp/k_scope" "${cx[@]}"
cp -r "$tmp/k" "$tmp/k3"
kedit "$tmp/k3" 'r["theorem_type"] = r["theorem_type"].replace(".checkedSync", ".legacySync")'
expect k_weak_type 3 certificateMismatch - replay --strict --certificate "$tmp/k3" "${cx[@]}"
grep -q "theorem type" "$tmp/k_weak_type.log" ||
  { echo "FAIL k_weak_type: the reason is not the theorem type"; fails=$((fails + 1)); }
cp -r "$tmp/k" "$tmp/k4"
kedit "$tmp/k4" 'r["profile"] = "legacy-sync"'
expect k_weak_profile 3 - - replay --strict --certificate "$tmp/k4" "${cx[@]}"
# A dependency revision that differs from this checkout: replay --strict rejects it; revalidate
# checks the certificate in this environment and records both environments.
cp -r "$tmp/k" "$tmp/k5"
kedit "$tmp/k5" 'r["environment"]["dependencies"] = [dict(d, rev="0" * 40) if d["name"] == "lean-rj-isa" else d for d in r["environment"]["dependencies"]]'
expect k_dep_strict 3 - - replay --strict --certificate "$tmp/k5" "${cx[@]}"
grep -q "lean-rj-isa" "$tmp/k_dep_strict.log" ||
  { echo "FAIL k_dep_strict: the reason does not name lean-rj-isa"; fails=$((fails + 1)); }
expect k_dep_replay 1 - - replay --certificate "$tmp/k5" "${cx[@]}"
expect k_dep_revalidate 1 - - revalidate --certificate "$tmp/k5" "${cx[@]}" --out "$tmp/k5r"
if ! grep -q '"0000000000000000000000000000000000000000"' "$tmp/k5r/revalidation.json" \
    || ! grep -q '"163deaa3730c44798a8835e958f1bae61b137061"' "$tmp/k5r/revalidation.json" \
    || ! grep -q '"entry_assumption": "AbiEntry"' "$tmp/k5r/revalidation.json" \
    || ! grep -q '"profile": "checked-sync"' "$tmp/k5r/revalidation.json"; then
  echo "FAIL k_dep_revalidate: revalidation.json lacks an environment or the profile"
  fails=$((fails + 1))
fi
# A tampered witness: its sha256 differs; with the sha256 updated, the witness does not show the
# recorded difference (UNKNOWN). Neither is a counterexample.
cp -r "$tmp/k" "$tmp/k6"
python3 - "$tmp/k6/rjdiff/input.json" <<'EOF2'
import json, sys
p = sys.argv[1]
j = json.load(open(p))
j["scalars"][0]["value"] = "0x5"
json.dump(j, open(p, "w"))
EOF2
expect k_witness_hash 3 - - replay --strict --certificate "$tmp/k6" "${cx[@]}"
kedit "$tmp/k6" 'import hashlib; r["counterexample"]["witness_sha256"] = hashlib.sha256(open(sys.argv[1].replace("result.json", "rjdiff/input.json"), "rb").read()).hexdigest()'
expect k_witness_replay 2 - - replay --strict --certificate "$tmp/k6" "${cx[@]}"
grep -q "does not show the recorded difference" "$tmp/k_witness_replay.log" ||
  { echo "FAIL k_witness_replay: the reason is not the witness replay"; fails=$((fails + 1)); }
# A certificate of format 1 (no StrictTV3 type): replay --strict gives UNKNOWN.
cp -r "$tmp/k" "$tmp/k7"
kedit "$tmp/k7" 'del r["format"]'
expect k_format1 2 - - replay --strict --certificate "$tmp/k7" "${cx[@]}"

# (j) The checked module (RjLLVM.CheckedModule, RjLLVM.AttrPolicy): mutations of fill_i32's
# input.ll through `rjtv contract`. Each one is outside the supported class (UNKNOWN), has
# undefined behaviour (UNKNOWN), or contradicts the contract (INVALID INPUT); an extra unused
# declaration is harmless and gives the same canonical contract.
python3 - "$fill/input.ll" "$tmp" <<'EOF'
import sys
src, d = open(sys.argv[1]).read(), sys.argv[2]
def mut(name, old, new, extra=""):
    assert old in src, (name, old)
    open(f"{d}/{name}.ll", "w").write(src.replace(old, new, 1) + extra)
mut("j_ordinary", "define amdgpu_kernel void @fill_i32", "define void @fill_i32")
mut("j_group_conflict", "local_unnamed_addr #1 {", "local_unnamed_addr #1 #2 {",
    'attributes #2 = { "target-cpu"="gfx950" }\n')
mut("j_wrong_cpu", '"amdgpu-no-wwm" "target-cpu"="gfx1250"', '"amdgpu-no-wwm" "target-cpu"="gfx1200"')
mut("j_wrong_decl", "range(i32 0, 1024) i32 @llvm.amdgcn.workitem.id.x()",
    "range(i32 0, 16) i32 @llvm.amdgcn.workitem.id.x()")
mut("j_store_metadata", "store i32 %value, ptr addrspace(1) %p, align 4",
    "store i32 %value, ptr addrspace(1) %p, align 4, !nontemporal !2", "!2 = !{i32 1}\n")
mut("j_readonly_store", "nofree writeonly captures(none) %out", "nofree readonly captures(none) %out")
mut("j_range_param", "i32 %value)", "i32 range(i32 0, 10) %value)")
mut("j_extra_decl", "attributes #0", "declare i32 @helper(i32)\n\nattributes #0")
EOF
expect j_ordinary 2 - - contract --source "$tmp/j_ordinary.ll" --kernel fill_i32
expect j_add3_fn 2 - - contract --source fixtures/add3_fn/input.ll --kernel add3
expect j_group_conflict 3 - - contract --source "$tmp/j_group_conflict.ll" --kernel fill_i32
expect j_wrong_cpu 3 - - contract --source "$tmp/j_wrong_cpu.ll" --kernel fill_i32
expect j_wrong_decl 2 - - contract --source "$tmp/j_wrong_decl.ll" --kernel fill_i32
expect j_store_metadata 2 - - contract --source "$tmp/j_store_metadata.ll" --kernel fill_i32
expect j_readonly_store 2 - - contract --source "$tmp/j_readonly_store.ll" --kernel fill_i32
expect j_range_param 2 - - contract --source "$tmp/j_range_param.ll" --kernel fill_i32
expect j_extra_decl 0 - - contract --source "$tmp/j_extra_decl.ll" --kernel fill_i32
for c in "ordinary:ordinary function" "group_conflict:conflicting attributes" \
    "wrong_cpu:target-cpu" "wrong_decl:range(i32 0, 16)" "store_metadata:!nontemporal" \
    "readonly_store:readonly" "range_param:range(i32 0, 10)"; do
  if ! grep -qF "${c#*:}" "$tmp/j_${c%%:*}.log"; then
    echo "FAIL j_${c%%:*}: the reason does not name ${c#*:}"; fails=$((fails + 1))
  fi
done
grep -q "sourceUndefined" "$tmp/j_readonly_store.log" ||
  { echo "FAIL j_readonly_store: not sourceUndefined"; fails=$((fails + 1)); }
"$rjtv" contract --source "$fill/input.ll" --kernel fill_i32 >"$tmp/fill_contract.json" 2>&1
if ! cmp -s "$tmp/fill_contract.json" "$tmp/j_extra_decl.log"; then
  echo "FAIL j_extra_decl: the contract differs from fill_i32's"; fails=$((fails + 1))
fi

# (m) The kernel classes (docs/support.md, "Generated certificates"): the straight-line class
# (srcAnalyze), the class with definedness obligations (srcAnalyzeX; the obligations are the
# contract's precondition `pre`) and the control-flow class (cfSrcAnalyze). The contracts of the
# control-flow fixtures are the ones in contracts/; a kernel with obligations has a field `pre`.
cov="ifelse_i32 select_i32 uniform_i32 sum4_i32 sum_n_i32 prod_n_i32 add_nsw_i32 relu_i32 abs_i32 shlv_i32 minmax_i32 ordisj_i32 not_i32 lshrc_i32 sbfe_i32 smaska_i32 sshl_i32 smax_i32
bitop3_mux_i32 bitop3_mux_gisel_i32 bitop3_orand_i32 bitop3_orxor_i32 bitop3_andnot_i32 bitop3_shared_i32"
# The uniform-scalar fixtures (SALU code on the scalar argument): each one also has a GlobalISel
# build in fixtures/<name>_gi (the same input.ll, `llc -global-isel=1`).
sal="sbfe_i32 smaska_i32 sshl_i32 smax_i32"
for k in $cov; do
  expect "m_contract_$k" 0 - - contract --source "fixtures/$k/input.ll" --kernel "$k"
  cp "$tmp/m_contract_$k.log" "$tmp/$k.json"
done
cfk="ifelse_i32 select_i32 uniform_i32 sum4_i32 sum_n_i32 prod_n_i32"
# The VOPD fixtures (v_dual_* pairs in the body): SelectionDAG and GlobalISel builds, the
# prefetch fixture pfst_add_i32 and the regression slsr_nuwnsw (llvm/llvm-project#249147, base
# O3-sdag; its contract.json is the one of rjtv contract).
vopdk="vopd_i32 vopd_bitop_i32_gisel vopd_lit_i32 pfst_add_i32"
for k in $vopdk slsr_nuwnsw; do
  expect "m_contract_$k" 0 - - contract --source "fixtures/$k/input.ll" --kernel "$k"
  cp "$tmp/m_contract_$k.log" "$tmp/$k.json"
done
python3 -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1])) == json.load(open(sys.argv[2])) else 1)' \
  "$tmp/slsr_nuwnsw.json" fixtures/slsr_nuwnsw/contract.json ||
  { echo "FAIL m_contract_slsr_nuwnsw: not the contract of fixtures/slsr_nuwnsw/contract.json"; fails=$((fails + 1)); }
bufk="bufld_i32 bufcopy_i32 bufslsr_i32 bufld_i32_gisel bufcopy_i32_gisel bufslsr_i32_gisel"
for k in $cfk; do
  python3 -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1])) == json.load(open(sys.argv[2])) else 1)' \
    "$tmp/$k.json" "contracts/$k.json" ||
    { echo "FAIL m_contract_$k: not the contract of contracts/$k.json"; fails=$((fails + 1)); }
done
# The number of obligations of each kernel: never dropped.
for kn in add_nsw_i32:1 abs_i32:1 shlv_i32:1 ordisj_i32:1 relu_i32:0 minmax_i32:0 not_i32:0 \
    lshrc_i32:0 ifelse_i32:0 select_i32:0 uniform_i32:0 sum4_i32:0 sum_n_i32:0 prod_n_i32:0 \
    bitop3_mux_i32:0 bitop3_mux_gisel_i32:0 bitop3_orand_i32:0 bitop3_orxor_i32:0 \
    bitop3_andnot_i32:0 bitop3_shared_i32:0 sbfe_i32:0 smaska_i32:0 sshl_i32:0 smax_i32:0; do
  n="$(python3 -c 'import json,sys; print(len(json.load(open(sys.argv[1])).get("pre", [])))' "$tmp/${kn%%:*}.json")"
  [ "$n" = "${kn##*:}" ] ||
    { echo "FAIL m_pre_${kn%%:*}: $n obligations in the contract, expected ${kn##*:}"; fails=$((fails + 1)); }
done
python3 -c 'import json,sys; sys.exit(0 if any(e.get("lean","") == "(.bin (.add false true) (.buf 2) (.buf 1))" for e in json.load(open(sys.argv[1])).get("pre", [])) else 1)' "$tmp/add_nsw_i32.json" ||
  { echo "FAIL m_pre_add_nsw_i32: the obligation is not add nsw of b and a"; fails=$((fails + 1)); }
python3 -c 'import json,sys; sys.exit(0 if any(e.get("text","").startswith("add nsw of b[l] and a[l] is not poison") for e in json.load(open(sys.argv[1])).get("pre", [])) else 1)' "$tmp/add_nsw_i32.json" ||
  { echo "FAIL m_pre_add_nsw_i32: no readable text"; fails=$((fails + 1)); }
# A contract that does not state exactly the canonical obligations: INVALID INPUT, before Lean.
an=fixtures/add_nsw_i32
python3 - "$tmp/add_nsw_i32.json" "$tmp" <<'EOF2'
import json, sys
c, d = json.load(open(sys.argv[1])), sys.argv[2]
def w(name, f):
    j = json.loads(json.dumps(c)); f(j); json.dump(j, open(f"{d}/{name}.json", "w"), indent=2)
w("pre_dropped", lambda j: j.pop("pre"))
w("pre_empty", lambda j: j.__setitem__("pre", []))
w("pre_weaker", lambda j: j["pre"][0].__setitem__("lean", "(.bin (.add true false) (.buf 2) (.buf 1))"))
w("pre_noncanon", lambda j: j["pre"][0].__setitem__("lean", "(.bin (.add false true) (.buf 2) (.buf 1)) sorry"))
w("pre_extra", lambda j: j["pre"].append(j["pre"][0]))
w("pre_on_cf", lambda j: j.__setitem__("kernel", "ifelse_i32"))
EOF2
if [ "$have_mc" = 1 ]; then
  for m in pre_dropped pre_empty pre_weaker pre_extra; do
    expect "m_$m" 3 mismatch "$tmp/m_$m" prove --source "$an/input.ll" --asm "$an/kernel.s" \
      --kernel add_nsw_i32 --contract "$tmp/$m.json" --out "$tmp/m_$m" --profile checked-sync
  done
  grep -q "definedness obligations of the source" "$tmp/m_pre_dropped.log" ||
    { echo "FAIL m_pre_dropped: the reason does not name the obligations"; fails=$((fails + 1)); }
  # Obligations stated for a kernel that has none (ifelse_i32): INVALID INPUT.
  expect m_pre_on_cf 3 mismatch "$tmp/m_pre_on_cf" prove --source fixtures/ifelse_i32/input.ll \
    --asm fixtures/ifelse_i32/kernel.s --kernel ifelse_i32 --contract "$tmp/pre_on_cf.json" \
    --out "$tmp/m_pre_on_cf" --profile checked-sync
  expect m_pre_noncanon 3 malformed "$tmp/m_pre_noncanon" prove --source "$an/input.ll" \
    --asm "$an/kernel.s" --kernel add_nsw_i32 --contract "$tmp/pre_noncanon.json" \
    --out "$tmp/m_pre_noncanon" --profile checked-sync
  # The control-flow class has no level 2: UNKNOWN with the reason, before Lean.
  for k in $cfk; do
    expect "m_cf_async_$k" 2 openObligation "$tmp/m_cf_async_$k" prove \
      --source "fixtures/$k/input.ll" --asm "fixtures/$k/kernel.s" --kernel "$k" \
      --contract "contracts/$k.json" --out "$tmp/m_cf_async_$k" --profile checked-async
    grep -q "no level-2" "$tmp/m_cf_async_$k.log" ||
      { echo "FAIL m_cf_async_$k: the reason is not the missing level 2"; fails=$((fails + 1)); }
  done
  # rjtv gen writes the modules of each class at each level it has (no Lean run).
  for k in $cov; do
    for p in checked-sync checked-async; do
      want=0
      case " $cfk " in *" $k "*) [ "$p" = checked-async ] && want=2 ;; esac
      expect "m_gen_${k}_$p" "$want" - - gen --source "fixtures/$k/input.ll" \
        --asm "fixtures/$k/kernel.s" --kernel "$k" --out "$tmp/mg_${k}_$p" --profile "$p"
    done
  done
  grep -q "class=controlFlow" "$tmp/m_gen_ifelse_i32_checked-sync.log" ||
    { echo "FAIL m_gen_ifelse_i32: not the control-flow class"; fails=$((fails + 1)); }
  grep -q "obl_async_of_checks" "$tmp/mg_add_nsw_i32_checked-async/gen/RjTV/Gen/Strict.lean" ||
    { echo "FAIL m_gen_add_nsw_i32: not obl_async_of_checks"; fails=$((fails + 1)); }
  grep -q "cf_sync_of_checks" "$tmp/mg_select_i32_checked-sync/gen/RjTV/Gen/Strict.lean" ||
    { echo "FAIL m_gen_select_i32: not cf_sync_of_checks"; fails=$((fails + 1)); }
  # Buffer resources (`ptr addrspace(8)`, raw buffer intrinsics, buffer_load_b32 and
  # buffer_store_b32; docs/support.md): the contract has the V# descriptor; level 1 is generated,
  # level 2 is UNKNOWN (no timing row for the buffer instructions) before any Lean run.
  for k in $bufk; do
    expect "m_contract_$k" 0 - - contract --source "fixtures/$k/input.ll" --kernel "$k"
    cp "$tmp/m_contract_$k.log" "$tmp/$k.json"
    python3 -c 'import json,sys; a=[x for x in json.load(open(sys.argv[1]))["args"] if x["kind"]=="buffer_resource"]; d=a[0]["descriptor"]; sys.exit(0 if a and d["num_records"]==128 and d["stride"]==0 and d["swizzle"] is False and d["oob_select"]==0 else 1)' "$tmp/$k.json" ||
      { echo "FAIL m_contract_$k: no buffer resource with the V# descriptor"; fails=$((fails + 1)); }
    expect "m_gen_${k}_checked-sync" 0 - - gen --source "fixtures/$k/input.ll" \
      --asm "fixtures/$k/kernel.s" --kernel "$k" --out "$tmp/mg_${k}_checked-sync" --profile checked-sync
    expect "m_buf_async_$k" 2 openObligation "$tmp/m_buf_async_$k" prove \
      --source "fixtures/$k/input.ll" --asm "fixtures/$k/kernel.s" --kernel "$k" \
      --contract "$tmp/$k.json" --out "$tmp/m_buf_async_$k" --profile checked-async
    grep -q "raw buffer instruction" "$tmp/m_buf_async_$k.log" ||
      { echo "FAIL m_buf_async_$k: the reason is not the buffer instruction"; fails=$((fails + 1)); }
  done
fi

# (v) The vector class (vSrcAnalyze, StrictAsmV; docs/support.md): the PR kernel
# t_max_i16_v_test_imax_sge_v3i16 (fixtures/vmax_v3i16), the adapted cvt kernel that stores to
# out + 32 * tid (fixtures/vcvt_v7i8) and the PR cvt kernel that stores to %out without a
# work-item index (fixtures/vcvt_v7i8_racy: every work-item writes the same 28 bytes; never
# VERIFIED). The fixtures are VERIFIED at checked-sync (head and base code); a mutant is never
# VERIFIED, with the exact verdict where it is stable (the source checks, the contract, the
# profile, the target checks before Lean).
vmaxk=t_max_i16_v_test_imax_sge_v3i16
vcvtk=t_cvt_f32_ubyte_load_v7i8_to_v7f32
for c in vmax_v3i16:$vmaxk vcvt_v7i8:$vcvtk; do
  d="fixtures/${c%%:*}"
  expect "v_contract_${c%%:*}" 0 - - contract --source "$d/input.ll" --kernel "${c##*:}"
  python3 -c 'import json,sys; sys.exit(0 if json.load(open(sys.argv[1])) == json.load(open(sys.argv[2])) else 1)' \
    "$tmp/v_contract_${c%%:*}.log" "$d/contract.json" ||
    { echo "FAIL v_contract_${c%%:*}: not the contract of $d/contract.json"; fails=$((fails + 1)); }
done
python3 -c 'import json,sys; a={x["name"]: x for x in json.load(open(sys.argv[1]))["args"]}; sys.exit(0 if (a["out"]["stride"], a["out"]["size_bytes"], a["out"]["align"], a["out"]["access"], a["aptr"]["access"]) == (8, 256, 4, "write", "read") else 1)' \
  fixtures/vmax_v3i16/contract.json ||
  { echo "FAIL v_contract_vmax_v3i16: not stride 8, 256 bytes, align 4"; fails=$((fails + 1)); }
# The racy kernel: rjtv contract refuses it (footOk: the work-items write the same bytes).
expect v_contract_racy 2 - - contract --source fixtures/vcvt_v7i8_racy/input.ll --kernel "$vcvtk"
grep -q "work-items write the same bytes" "$tmp/v_contract_racy.log" ||
  { echo "FAIL v_contract_racy: the reason is not the shared bytes"; fails=$((fails + 1)); }
# Source mutants (the `mut` helper of (j)). Expected class (vSrcAnalyze accepts the mutant) or
# not, by mutant: wrong GEP stride, smin for smax, a wrong operand, a changed store offset are in
# the class (their own canonical contract); sitofp for uitofp is not (UNKNOWN before Lean).
python3 - fixtures/vmax_v3i16/input.ll fixtures/vcvt_v7i8/input.ll "$tmp" <<'EOF'
import sys
vmax, vcvt, d = open(sys.argv[1]).read(), open(sys.argv[2]).read(), sys.argv[3]
def mut(src, name, old, new, count=1):
    assert src.count(old) >= count, (name, old)
    open(f"{d}/{name}.ll", "w").write(src.replace(old, new, count))
mut(vmax, "vm_gep_stride", "getelementptr [8 x i8], ptr addrspace(1) %aptr",
    "getelementptr [4 x i8], ptr addrspace(1) %aptr")
mut(vmax, "vm_smin", "@llvm.smax.v3i16", "@llvm.smin.v3i16", 2)
mut(vmax, "vm_operand", "(<3 x i16> %a, <3 x i16> %b)", "(<3 x i16> %a, <3 x i16> %a)")
mut(vmax, "vm_store_off", "getelementptr [8 x i8], ptr addrspace(1) %out",
    "getelementptr [16 x i8], ptr addrspace(1) %out")
mut(vcvt, "vc_sitofp", "uitofp <7 x i8>", "sitofp <7 x i8>")
mut(vcvt, "vc_gep_stride", "getelementptr [8 x i8], ptr addrspace(1) %in",
    "getelementptr [4 x i8], ptr addrspace(1) %in")
mut(vcvt, "vc_store_off", "getelementptr <7 x float>, ptr addrspace(1) %out",
    "getelementptr <15 x float>, ptr addrspace(1) %out")
EOF
vmut="vm_gep_stride:$vmaxk:vmax_v3i16 vm_smin:$vmaxk:vmax_v3i16 vm_operand:$vmaxk:vmax_v3i16
vm_store_off:$vmaxk:vmax_v3i16 vc_gep_stride:$vcvtk:vcvt_v7i8 vc_store_off:$vcvtk:vcvt_v7i8"
for c in $vmut; do
  m="${c%%:*}"; r="${c#*:}"
  expect "v_contract_$m" 0 - - contract --source "$tmp/$m.ll" --kernel "${r%%:*}"
  cp "$tmp/v_contract_$m.log" "$tmp/$m.json"
done
expect v_contract_vc_sitofp 2 unsupportedSource - contract --source "$tmp/vc_sitofp.ll" --kernel "$vcvtk"
grep -q "vSrcAnalyze" "$tmp/v_contract_vc_sitofp.log" ||
  { echo "FAIL v_contract_vc_sitofp: the reason does not name the analysis"; fails=$((fails + 1)); }
# The stride and offset mutants have another canonical contract than the fixture.
for m in vm_gep_stride vm_store_off vc_gep_stride vc_store_off; do
  if cmp -s <(python3 -m json.tool --sort-keys "$tmp/$m.json") \
      <(python3 -m json.tool --sort-keys "fixtures/$( [ "${m#vm_}" != "$m" ] && echo vmax_v3i16 || echo vcvt_v7i8)/contract.json"); then
    echo "FAIL v_contract_$m: the same contract as the fixture"; fails=$((fails + 1))
  fi
done
if [ "$have_mc" = 1 ]; then
  # The checks before Lean: the racy kernel with the contract that its analysis would give
  # (fixtures/vcvt_v7i8_racy/contract.json, by hand: stride 0, 28 bytes) is UNKNOWN with the
  # footOk reason; checked-async is UNKNOWN for the class; sitofp is UNKNOWN (no analysis); a
  # mutant with the fixture's contract is UNKNOWN (not the canonical contract).
  vr=fixtures/vcvt_v7i8_racy
  for k in kernel.s kernel.base.s; do
    expect "v_racy_$k" 2 unsupportedSource "$tmp/v_racy_$k" prove --source "$vr/input.ll" \
      --asm "$vr/$k" --kernel "$vcvtk" --contract "$vr/contract.json" --out "$tmp/v_racy_$k" \
      --profile checked-sync
    grep -q "work-items write the same bytes" "$tmp/v_racy_$k.log" ||
      { echo "FAIL v_racy_$k: the reason is not the shared bytes"; fails=$((fails + 1)); }
  done
  expect v_racy_adapted_contract 2 - "$tmp/v_racy_ac" prove --source "$vr/input.ll" \
    --asm "$vr/kernel.s" --kernel "$vcvtk" --contract fixtures/vcvt_v7i8/contract.json \
    --out "$tmp/v_racy_ac" --profile checked-sync
  for c in vmax_v3i16:$vmaxk vcvt_v7i8:$vcvtk; do
    d="fixtures/${c%%:*}"
    expect "v_async_${c%%:*}" 2 openObligation "$tmp/v_async_${c%%:*}" prove --source "$d/input.ll" \
      --asm "$d/kernel.s" --kernel "${c##*:}" --contract "$d/contract.json" \
      --out "$tmp/v_async_${c%%:*}" --profile checked-async
    grep -q "checked-sync only" "$tmp/v_async_${c%%:*}.log" ||
      { echo "FAIL v_async_${c%%:*}: the reason is not the missing level 2"; fails=$((fails + 1)); }
    grep -q '"kernel_class": "vector"' "$tmp/v_async_${c%%:*}/result.json" ||
      { echo "FAIL v_async_${c%%:*}: result.json does not name the vector class"; fails=$((fails + 1)); }
    # rjtv gen writes the five modules of the class (no Lean run).
    expect "v_gen_${c%%:*}" 0 - - gen --source "$d/input.ll" --asm "$d/kernel.s" \
      --kernel "${c##*:}" --out "$tmp/vg_${c%%:*}" --profile checked-sync
    grep -q "class=vector" "$tmp/v_gen_${c%%:*}.log" ||
      { echo "FAIL v_gen_${c%%:*}: not the vector class"; fails=$((fails + 1)); }
    grep -q "StrictAsmV.sync_of_checks" "$tmp/vg_${c%%:*}/gen/RjTV/Gen/Strict.lean" ||
      { echo "FAIL v_gen_${c%%:*}: not StrictAsmV.sync_of_checks"; fails=$((fails + 1)); }
  done
  expect v_sitofp 2 unsupportedSource "$tmp/v_sitofp" prove --source "$tmp/vc_sitofp.ll" \
    --asm fixtures/vcvt_v7i8/kernel.s --kernel "$vcvtk" --contract fixtures/vcvt_v7i8/contract.json \
    --out "$tmp/v_sitofp" --profile checked-sync
  for m in vm_gep_stride vm_store_off vc_gep_stride vc_store_off; do
    f=vmax_v3i16; k=$vmaxk
    [ "${m#vc_}" != "$m" ] && { f=vcvt_v7i8; k=$vcvtk; }
    expect "v_fixture_contract_$m" 2 unsupportedSource "$tmp/vfc_$m" prove --source "$tmp/$m.ll" \
      --asm "fixtures/$f/kernel.s" --kernel "$k" --contract "fixtures/$f/contract.json" \
      --out "$tmp/vfc_$m" --profile checked-sync
  done
fi

# The cases below run Lean on the certificate modules: the registry modules must be built
# (`lake build`, the default targets), the generated one needs about 6 GB.
# RJTV_TEST_NO_PROOF=1 skips them (the GitHub-hosted CI job).
if [ "${RJTV_TEST_NO_PROOF:-0}" != 1 ]; then
  if [ "$have_mc" != 1 ]; then echo "FAIL: the proof cases need the pinned llvm-mc"; fails=$((fails + 1)); fi
  # The cases with Lean run as parallel jobs (scripts/test_jobs.sh, RJTV_TEST_JOBS); a case that
  # reads the certificate of an earlier case is in the job of that case.
  case_i_sync() {
    # (i) checked-sync and checked-async on the registry: VERIFIED, StrictTV3 of the profile.
    expect i_checked_sync 0 - "$tmp/i1" prove \
      --source "$fill/input.ll" --asm "$fill/kernel.s" --kernel fill_i32 \
      --contract contracts/fill32.json --out "$tmp/i1" --profile checked-sync
    if ! grep -q '"profile": "checked-sync"' "$tmp/i1/result.json" \
        || ! grep -q '"guarantee": "SYNC_MODEL"' "$tmp/i1/result.json" \
        || ! grep -q 'full_source_defined\|fidelity' "$tmp/i1/result.json" \
        || ! grep -q '"library_theorem": "RjLLVM.Strict.AsmExamples.FillI32.sync"' "$tmp/i1/result.json"; then
      echo "FAIL i_checked_sync: result.json lacks the profile, the theorem or the open obligations"
      fails=$((fails + 1))
    fi
    # The trusted components name the entry assumption and the assembler.
    if ! grep -q 'RjLLVM.Gen.AbiEntry' "$tmp/i1/result.json" \
        || ! grep -q '"kind": "assembler"' "$tmp/i1/result.json" \
        || ! grep -q 'the assembler llvm-mc' "$tmp/i1/result.json"; then
      echo "FAIL i_checked_sync: result.json does not name the entry assumption or the assembler"
      fails=$((fails + 1))
    fi
    grep -q '^    .checkedSync$' "$tmp/i1/Cert.lean" ||
      { echo "FAIL i_checked_sync: Cert.lean does not state .checkedSync"; fails=$((fails + 1)); }
    expect i_checked_sync_strict 0 - - replay --strict --certificate "$tmp/i1" \
      --source "$fill/input.ll" --asm "$fill/kernel.s"
    # Changed words in code.json (and the matching sha256): code.json differs from the words of
    # kernel.s.
    cp -r "$tmp/i1" "$tmp/i1c"
    python3 - "$tmp/i1c/code.json" <<'EOF2'
import json, sys
p = sys.argv[1]
j = json.load(open(p))
j["words"][-2] ^= 1
open(p, "w").write(json.dumps(j, separators=(",", ":")) + "\n")
EOF2
    kedit "$tmp/i1c" 'import hashlib; r["code"]["sha256"] = hashlib.sha256(open(sys.argv[1].replace("result.json", "code.json"), "rb").read()).hexdigest()'
    expect i_changed_words 3 certificateMismatch - replay --strict --certificate "$tmp/i1c" \
      --source "$fill/input.ll" --asm "$fill/kernel.s"
    grep -q "code.json differs" "$tmp/i_changed_words.log" ||
      { echo "FAIL i_changed_words: the reason is not code.json"; fails=$((fails + 1)); }
    # A weakened type in Cert.lean (and the matching sha256): the text differs from the one rjtv
    # writes for these inputs and this profile.
    cp -r "$tmp/i1" "$tmp/i1w"
    sed -i 's/^    .checkedSync$/    .legacySync/' "$tmp/i1w/Cert.lean"
    kedit "$tmp/i1w" 'import hashlib; r["inputs"]["certificate"]["sha256"] = hashlib.sha256(open(sys.argv[1].replace("result.json", "Cert.lean"), "rb").read()).hexdigest()'
    expect i_weak_cert 3 certificateMismatch - replay --strict --certificate "$tmp/i1w" \
      --source "$fill/input.ll" --asm "$fill/kernel.s"
    grep -q "Cert.lean differs" "$tmp/i_weak_cert.log" ||
      { echo "FAIL i_weak_cert: the reason is not Cert.lean"; fails=$((fails + 1)); }
  }
  case_i_async() {
    expect i_checked_async 0 - "$tmp/i2" prove \
      --source "$add3o0/input.ll" --asm "$add3o0/kernel.s" --kernel add3_i32 \
      --contract contracts/add3_32.json --out "$tmp/i2" --profile checked-async
    grep -q '"library_theorem": "RjLLVM.Strict.AsmExamples.Add3I32O0.async"' "$tmp/i2/result.json" ||
      { echo "FAIL i_checked_async: not the -O0 async theorem"; fails=$((fails + 1)); }
    # The timing report: A-ASYNC, A-WAIT0, A-END are theorems about the lean-rj-isa async mode;
    # A-CAPTURE, A-STORE-VIS, A-PREFETCH and Fair stay model assumptions.
    python3 -c 'import json,sys; t=json.load(open(sys.argv[1]))["timing_model"]; sys.exit(0 if t["model_assumptions"] == ["A-CAPTURE", "A-STORE-VIS", "A-PREFETCH", "Fair (completion only)"] and t["theorems_in_lean_rj_isa_mode"] == ["A-ASYNC", "A-WAIT0", "A-END"] else 1)' "$tmp/i2/result.json" ||
      { echo "FAIL i_checked_async: the report lacks the split of the async assumptions"; fails=$((fails + 1)); }
  }
  case_f_fill() {
    # (f) prove on the real fill fixture: VERIFIED tv2. The case also checks that
    # contracts/fill32.json is the canonical contract of the registry (else: unsupportedSource).
    # The machine code is the code object: the words of its kernel symbol select the same entry.
    expect f_prove_fill 0 - "$tmp/f" prove \
      --source "$fill/input.ll" --target "$fill/kernel.hsaco" --kernel fill_i32 \
      --contract contracts/fill32.json --out "$tmp/f"
    if ! grep -q '"guarantee": "ASYNC_MODEL"' "$tmp/f/result.json" \
        || ! grep -q '"profile": "checked-async"' "$tmp/f/result.json"; then
      echo "FAIL f_prove_fill: a default VERIFIED must be checked-async, ASYNC_MODEL"
      fails=$((fails + 1))
    fi
    if ! head -1 "$tmp/f_prove_fill.log" | grep -q 'VERIFIED tv2 .*StrictAsm entry=AbiEntry profile=' ||
       ! grep -q '"certificate_type": "StrictAsm"' "$tmp/f/result.json" ||
       ! grep -q '"entry_assumption": "AbiEntry"' "$tmp/f/result.json"; then
      echo "FAIL f_prove_fill: missing assembly scope"
      fails=$((fails + 1))
    fi
    if ! grep -q '"level": "tv2"' "$tmp/f/result.json"; then
      echo "FAIL f_prove_fill: result.json does not record level tv2"
      fails=$((fails + 1))
    fi

    # (e) replay with a source that differs from the certificate copy.
    cp "$fill/input.ll" "$tmp/changed.ll"
    echo "; changed" >>"$tmp/changed.ll"
    expect e_replay_changed_source 3 - - replay \
      --certificate "$tmp/f" --source "$tmp/changed.ll" --target "$fill/kernel.hsaco"

    # replay with the same files gives the recorded verdict.
    expect replay_same 0 - - replay \
      --certificate "$tmp/f" --source "$fill/input.ll" --target "$fill/kernel.hsaco"
    if ! grep -q "matches the recorded verdict" "$tmp/replay_same.log"; then
      echo "FAIL replay_same: the verdict does not match the recorded verdict"
      fails=$((fails + 1))
    fi
  }
  case_f_add3() {
    # The same for add3_i32 and contracts/add3_32.json: VERIFIED tv2.
    expect f_prove_add3 0 - "$tmp/f3" prove \
      --source "$add3/input.ll" --asm "$add3/kernel.s" --kernel add3_i32 \
      --contract contracts/add3_32.json --out "$tmp/f3"
    if ! grep -q '"level": "tv2"' "$tmp/f3/result.json"; then
      echo "FAIL f_prove_add3: result.json does not record level tv2"
      fails=$((fails + 1))
    fi
  }
  case_f_add3_O0() {
    # The same for add3_i32 compiled with -O0: the registry entry of the -O0 words
    # (RjLLVM.Strict.AsmExamples.Add3I32O0), selected by the instruction words. VERIFIED tv2.
    expect f_prove_add3_O0 0 - "$tmp/f30" prove \
      --source "$add3o0/input.ll" --asm "$add3o0/kernel.s" --kernel add3_i32 \
      --contract contracts/add3_32.json --out "$tmp/f30"
    if ! grep -q '"level": "tv2"' "$tmp/f30/result.json"; then
      echo "FAIL f_prove_add3_O0: result.json does not record level tv2"
      fails=$((fails + 1))
    fi
    if ! grep -q '"library_theorem": "RjLLVM.Strict.AsmExamples.Add3I32O0.async"' \
        "$tmp/f30/result.json"; then
      echo "FAIL f_prove_add3_O0: result.json does not name the -O0 theorem"
      fails=$((fails + 1))
    fi

    # replay of the -O0 certificate selects the same entry and gives the recorded verdict.
    expect replay_add3_O0 0 - - replay \
      --certificate "$tmp/f30" --source "$add3o0/input.ll" --asm "$add3o0/kernel.s"
    if ! grep -q "matches the recorded verdict" "$tmp/replay_add3_O0.log"; then
      echo "FAIL replay_add3_O0: the verdict does not match the recorded verdict"
      fails=$((fails + 1))
    fi
  }
  case_g() {
    # (g) A kernel with no hand-written certificate: rjtv generates the checked-sync certificate
    # (`RjLLVMCli.Asm`) and the kernel checks it; then the strict replay. About 6 GB and one
    # minute for each of the two runs.
    xs=fixtures/xorsub_i32
    "$rjtv" contract --source "$xs/input.ll" --kernel xorsub_i32 >"$tmp/xorsub.json"
    expect g_prove_generated 0 - "$tmp/g" prove \
      --source "$xs/input.ll" --asm "$xs/kernel.s" --kernel xorsub_i32 \
      --contract "$tmp/xorsub.json" --out "$tmp/g" --profile checked-sync
    grep -q '"library_theorem": "RjTV.Gen.strict"' "$tmp/g/result.json" ||
      { echo "FAIL g_prove_generated: not the generated StrictAsm theorem"; fails=$((fails + 1)); }
    # No ELF module is generated: the source, the words, the body facts, the join, the theorem.
    for m in Src Code Tgt Join Strict; do
      [ -f "$tmp/g/gen/RjTV/Gen/$m.lean" ] ||
        { echo "FAIL g_prove_generated: no gen/RjTV/Gen/$m.lean"; fails=$((fails + 1)); }
    done
    if [ -d "$tmp/g/gen/RjTV/Gen/Kernel" ]; then
      echo "FAIL g_prove_generated: an ELF module was generated"; fails=$((fails + 1))
    fi
    expect g_replay_generated 0 - - replay --strict \
      --certificate "$tmp/g" --source "$xs/input.ll" --asm "$xs/kernel.s"
    if ! grep -q "matches the recorded verdict" "$tmp/g_replay_generated.log"; then
      echo "FAIL g_replay_generated: the verdict does not match the recorded verdict"
      fails=$((fails + 1))
    fi
  }
  job i_checked_sync case_i_sync
  job i_checked_async case_i_async
  job f_prove_fill case_f_fill
  job f_prove_add3 case_f_add3
  job f_prove_add3_O0 case_f_add3_O0
  job g_prove_generated case_g
fi

if [ "${RJTV_TEST_NO_PROOF:-0}" != 1 ]; then
  # (n) The kernel classes with Lean: each fixture at both levels. Expected: VERIFIED, except
  # level 2 (checked-async) of the control-flow class: UNKNOWN (openObligation; no Lean run).
  # About 1 minute and 6 GB for each generated certificate, 1.5 to 3 minutes for the
  # control-flow fixtures (ifelse_i32, uniform_i32, sum4_i32, sum_n_i32, prod_n_i32).
  for k in $cov; do
    for p in checked-sync checked-async; do
      want=0
      case " $cfk " in *" $k "*) [ "$p" = checked-async ] && want=2 ;; esac
      job "n_${k}_$p" expect "n_${k}_$p" "$want" - "$tmp/n_${k}_$p" prove --source "fixtures/$k/input.ll" \
        --asm "fixtures/$k/kernel.s" --kernel "$k" --contract "$tmp/$k.json" \
        --out "$tmp/n_${k}_$p" --profile "$p"
    done
  done
  # Buffer resources at level 1: VERIFIED (the GlobalISel fixtures have the same text; one of
  # them is proved). About 80 seconds and 6 GB each.
  for k in bufld_i32 bufcopy_i32 bufslsr_i32 bufslsr_i32_gisel; do
    job "n_${k}_checked-sync" expect "n_${k}_checked-sync" 0 - "$tmp/n_${k}_checked-sync" prove \
      --source "fixtures/$k/input.ll" --asm "fixtures/$k/kernel.s" --kernel "$k" \
      --contract "$tmp/$k.json" --out "$tmp/n_${k}_checked-sync" --profile checked-sync
  done
  # The GlobalISel builds of the uniform-scalar fixtures, at both levels.
  for k in $sal; do
    for p in checked-sync checked-async; do
      job "n_${k}_gi_$p" expect "n_${k}_gi_$p" 0 - "$tmp/n_${k}_gi_$p" prove --source "fixtures/${k}_gi/input.ll" \
        --asm "fixtures/${k}_gi/kernel.s" --kernel "$k" --contract "$tmp/$k.json" \
        --out "$tmp/n_${k}_gi_$p" --profile "$p"
    done
  done
  # The zero-offset bit-field extract (llvm/llvm-project#252368 before the fold): s_bfe_u32 with
  # offset 0 and width 25 in place of s_and_b32 with 0x1ffffff. The same value: VERIFIED.
  sed 's/s_and_b32 s0, s2, 0x1ffffff/s_bfe_u32 s0, s2, 0x190000/' fixtures/smaska_i32/kernel.s \
    >"$tmp/smaska_bfe0.s"
  grep -q "s_bfe_u32 s0, s2, 0x190000" "$tmp/smaska_bfe0.s" ||
    { echo "FAIL n_smaska_bfe0: no s_bfe_u32 in the edited kernel.s"; fails=$((fails + 1)); }
  job n_smaska_bfe0 expect n_smaska_bfe0 0 - "$tmp/n_smaska_bfe0" prove --source fixtures/smaska_i32/input.ll \
    --asm "$tmp/smaska_bfe0.s" --kernel smaska_i32 --contract "$tmp/smaska_i32.json" \
    --out "$tmp/n_smaska_bfe0" --profile checked-sync
  # VOPD (v_dual_*): the VOPD fixtures at both levels; slsr_nuwnsw (a buffer kernel) at level 1.
  for k in $vopdk; do
    for p in checked-sync checked-async; do
      job "n_${k}_$p" expect "n_${k}_$p" 0 - "$tmp/n_${k}_$p" prove --source "fixtures/$k/input.ll" \
        --asm "fixtures/$k/kernel.s" --kernel "$k" --contract "$tmp/$k.json" \
        --out "$tmp/n_${k}_$p" --profile "$p"
    done
  done
  job n_slsr_nuwnsw_checked-sync expect n_slsr_nuwnsw_checked-sync 0 - "$tmp/n_slsr_nuwnsw_checked-sync" \
    prove --source fixtures/slsr_nuwnsw/input.ll --asm fixtures/slsr_nuwnsw/kernel.s --kernel slsr_nuwnsw \
    --contract fixtures/slsr_nuwnsw/contract.json --out "$tmp/n_slsr_nuwnsw_checked-sync" --profile checked-sync
  # (v) The vector class with Lean: the fixtures, the PR-base code (kernel.base.s) and the source
  # mutants of (v) with their own canonical contracts and the unchanged kernel.s. Never VERIFIED
  # for a mutant (exit 1 or 2; INVALID INPUT is a failure of the test: the inputs are well formed);
  # a fixture is VERIFIED.
  case_v_nv() { # case_v_nv <name> <want: nv | v> <rjtv prove args...>
    local name="$1" want="$2"
    shift 2
    "$rjtv" prove "$@" >"$tmp/$name.log" 2>&1
    local got=$?
    local msg
    msg="$(head -n 1 "$tmp/$name.log")"
    if [ "$got" = 3 ] || { [ "$want" = nv ] && [ "$got" = 0 ]; } || [ "$got" -gt 3 ] ||
        { [ "$want" = v ] && [ "$got" != 0 ]; }; then
      echo "FAIL $name: exit $got: $msg"; fails=$((fails + 1)); return
    fi
    echo "ok   $name (exit $got): $msg"
  }
  # A fixture: the certificate type is StrictAsmV; replay --strict gives the recorded verdict.
  case_v_fixture() { # case_v_fixture <fixture> <kernel> <kernel.s file>
    local n="v_prove_${1}_$3" out="$tmp/vp_${1}_$3"
    case_v_nv "$n" v --source "fixtures/$1/input.ll" --asm "fixtures/$1/$3" --kernel "$2" \
      --contract "fixtures/$1/contract.json" --out "$out" --profile checked-sync
    head -n 1 "$tmp/$n.log" | grep -q 'VERIFIED tv2 .*StrictAsmV entry=VAbiEntry profile=checked-sync' ||
      { echo "FAIL $n: the summary line does not name StrictAsmV"; fails=$((fails + 1)); }
    grep -q '"certificate_type": "StrictAsmV"' "$out/result.json" &&
      grep -q '"theorem_type": "StrictAsmV ' "$out/result.json" ||
      { echo "FAIL $n: result.json does not name StrictAsmV"; fails=$((fails + 1)); }
    # The claim is about the full module (VRefines with VSeqRunE, v_kernel_sourceE), as for the
    # straight-line class: no projected-environment level.
    python3 -c 'import json,sys; r=json.load(open(sys.argv[1])); f=r["source_fidelity"]; sys.exit(0 if f["level"] == "parser-trusted" and "projected" not in json.dumps(f) and "projected environment" not in json.dumps(r["open_obligations"]) and "VSeqRunE" in r["claim"] else 1)' \
      "$out/result.json" || { echo "FAIL $n: the source fidelity is not the full module"; fails=$((fails + 1)); }
    "$rjtv" replay --strict --certificate "$out" --source "fixtures/$1/input.ll" \
      --asm "fixtures/$1/$3" >"$tmp/${n}_replay.log" 2>&1
    grep -q "matches the recorded verdict" "$tmp/${n}_replay.log" &&
      echo "ok   ${n}_replay: $(head -n 1 "$tmp/${n}_replay.log")" ||
      { echo "FAIL ${n}_replay: $(head -n 1 "$tmp/${n}_replay.log")"; fails=$((fails + 1)); }
  }
  for c in vmax_v3i16:$vmaxk vcvt_v7i8:$vcvtk; do
    for k in kernel.s kernel.base.s; do
      job "v_prove_${c%%:*}_$k" case_v_fixture "${c%%:*}" "${c##*:}" "$k"
    done
  done
  for c in $vmut; do
    m="${c%%:*}"; r="${c#*:}"
    job "v_mutant_$m" case_v_nv "v_mutant_$m" nv --source "$tmp/$m.ll" \
      --asm "fixtures/${r#*:}/kernel.s" --kernel "${r%%:*}" --contract "$tmp/$m.json" \
      --out "$tmp/vm_$m" --profile checked-sync
  done
  # The checks below read the certificates of the jobs above.
  job_join
  # result.json names the class and the obligations; the claim text states them.
  python3 - "$tmp/n_add_nsw_i32_checked-sync/result.json" <<'EOF2' ||
import json, sys
r = json.load(open(sys.argv[1]))
ok = r["kernel_class"] == "obligations" and len(r["contract"]["pre"]) == 1 and \
    "add nsw of b[l] and a[l]" in r["claim"] and "pre := [(.bin (.add false true)" in r["theorem_type"]
sys.exit(0 if ok else 1)
EOF2
    { echo "FAIL n_add_nsw_i32: result.json lacks the class or the obligations"; fails=$((fails + 1)); }
  grep -q '"kernel_class": "controlFlow"' "$tmp/n_ifelse_i32_checked-sync/result.json" ||
    { echo "FAIL n_ifelse_i32: result.json does not name the control-flow class"; fails=$((fails + 1)); }
  for c in n_ifelse_i32_checked-sync:ifelse_i32 n_add_nsw_i32_checked-async:add_nsw_i32; do
    job "n_replay_${c%%:*}" expect "n_replay_${c%%:*}" 0 - - replay --strict --certificate "$tmp/${c%%:*}" \
      --source "fixtures/${c##*:}/input.ll" --asm "fixtures/${c##*:}/kernel.s"
  done
fi
job_join

if [ "$fails" != 0 ]; then
  echo "test_rjtv: $fails FAILED"
  exit 1
fi
echo "test_rjtv: all passed"
