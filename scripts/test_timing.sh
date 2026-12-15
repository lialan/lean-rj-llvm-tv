#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# Timing regression suite (docs/timing.md, plan section 4 C4). Run from any directory.
#
# It runs the static scoreboard checker (RjLLVM.Timing.timing) on the kernel text of the six
# fixtures (each must pass) and on the wait mutants of scripts/mutate.py (each negative mutant
# must be rejected at the expected address by the expected rule; each positive control must
# pass). The text of a code object is read from the file (scripts/text_words.py), so the checker
# sees the mutated bytes. A mutant that the checker reports as notCovered (a decode failure, a
# class outside the timing table) fails the case: it is not a timing test that passed.
# It also checks that RjLLVMTest/Timing.lean pins the same words for every case.
# The mutants are made in a temporary directory and removed at the end.
#
# The vector-class cases (vcases below) run the ordered checker RjLLVM.Timing.VecCheck (vtiming)
# on the kernel bodies of llvm/llvm-project#252830 (t_max_i16_v_test_imax_sge_v3i16,
# t_cvt_f32_ubyte_load_v7i8_to_v7f32, O3-sdag, base and head) and of the adapted cvt kernel. The
# bodies are in this file (vbody); each is assembled with the pinned llvm-mc (scripts/asm_words.py
# --asm, scripts/llvm-mc.pin) and read from offset 0 (the addresses are byte offsets from the
# kernel entry). A mutant is the body with text edits (vmutate). When an original kernel.s is
# present (vorig), the script checks that its words are the words of the body here.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
export PATH="$HOME/.elan/bin:$PATH"

LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake build RjLLVM.Timing.Check RjLLVM.Timing.VecCheck >/dev/null ||
  { echo "FAIL: lake build RjLLVM.Timing.Check RjLLVM.Timing.VecCheck"; exit 1; }

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
fails=0
pass=0

# name | fixture | hsaco ('-' for the fixture's own) | expected verdict | expected address |
# expected rules (space-separated, each must occur) | what the case shows
cases=(
  "fill_i32|fill_i32|-|ok|||fixture"
  "add3_i32|add3_i32|-|ok|||fixture"
  "add3_i32_O0|add3_i32_O0|-|ok|||fixture (s_wait_xcnt; s_load_b64 s[2:3], s[2:3] overlap)"
  "xorsub_i32|xorsub_i32|-|ok|||fixture"
  "shlor_i32|shlor_i32|-|ok|||fixture"
  "madd_i32|madd_i32|-|ok|||fixture"
  "t_no_kmwait|add3_i32|m|reject|0x162c|readPending:s6@0x161c readPending:s7@0x161c|s_wait_kmcnt 0 removed: first base read of s[4:11]"
  "t_kmwait_load|add3_i32|m|reject|0x162c|readPending:s6@0x161c readPending:s7@0x161c|s_wait_kmcnt 0 -> s_wait_loadcnt 0 (wrong counter)"
  "t_kmwait1|add3_i32|m|reject|0x1624|waitNonZero@0x161c|s_wait_kmcnt 0 -> 1"
  "t_late_loadwait|add3_i32|m|reject|0x1650|readPending:v2@0x1638 readPending:v1@0x162c readPending:v3@0x1644 writePending:v1@0x162c|s_wait_loadcnt 0 moved after v_add3_u32"
  "t_loadwait1|add3_i32|m|reject|0x1650|waitNonZero@0x162c waitNonZero@0x1638 waitNonZero@0x1644|s_wait_loadcnt 0 -> 1"
  "t_loadwait_km|add3_i32|m|reject|0x1654|readPending:v2@0x1638 readPending:v1@0x162c readPending:v3@0x1644 writePending:v1@0x162c|s_wait_loadcnt 0 -> s_wait_kmcnt 0 (wrong counter)"
  "t_unknown_wait|add3_i32|m|reject|0x1650|unknownWait|s_wait_loadcnt 0 -> s_wait_dscnt 0 (unknown wait)"
  "t_store_src|add3_i32|m|reject|0x1660|overwriteUncaptured:v1@0x1654|v_add3_u32 rewrites v1 after the store that reads it"
  "t_mem_conflict|add3_i32|m|reject|0x1644|memConflict@0x162c memConflict@0x1638|a store while two loads are outstanding"
  "t_indep_alu|add3_i32|m|ok|||positive: v_mov_b32 v4, 0 in place of s_clause"
  "t_indep_alu_v0|add3_i32|m|ok|||positive: v_mov_b32 v4, v0 in place of s_clause"
  "t_no_xcnt|add3_i32_O0|m|reject|0x166c|overwriteUncaptured:s2@0x1650 overwriteUncaptured:s3@0x1650 overwriteUncaptured:s2@0x1658 overwriteUncaptured:s3@0x1660|s_wait_xcnt 0 removed: s_load_b64 s[2:3] overwrites a source"
  "t_xcnt1|add3_i32_O0|m|reject|0x1668|waitNonZero@0x1650 waitNonZero@0x1658 waitNonZero@0x1660|s_wait_xcnt 0 -> 1"
  "t_dup_load|add3_i32_O0|m|reject|0x162c|writePending:s0@0x1620 writePending:s1@0x1620|repeated s_load_b64 s[0:1] without the wait between"
  "t_overlap_nowait|add3_i32_O0|m|reject|0x1678|readPending:s6@0x1658 readPending:s7@0x1658|s_wait_kmcnt 0 after the s[2:3] overlap removed"
  "pf_add_i32|pf_add_i32|-|ok|||fixture (global_prefetch_b8 in the body)"
  "spf_add_i32|spf_add_i32|-|ok|||fixture (s_prefetch_data in the body)"
  "t_pf_kmwait_after|pf_add_i32|m|ok|||positive: only the prefetch reads s[6:7] before s_wait_kmcnt (A-PREFETCH)"
  "t_pf_no_kmwait|pf_add_i32|m|reject|0x1648|readPending:s6@0x1620 readPending:s7@0x1620|s_wait_kmcnt 0 removed: the load (not the prefetch) is rejected"
  "t_pf_no_loadwait|pf_add_i32|m|reject|0x1664|readPending:v2@0x1648 writePending:v2@0x1648 readPending:v3@0x1654|s_wait_loadcnt 0 removed"
  "t_pf_late_loadwait|pf_add_i32|m|reject|0x1660|readPending:v2@0x1648 writePending:v2@0x1648 readPending:v3@0x1654|s_wait_loadcnt 0 moved after v_add_nc_u32"
  "t_spf_no_kmwait|spf_add_i32|m|reject|0x1640|readPending:s6@0x1628 readPending:s7@0x1628|s_wait_kmcnt 0 removed: the load (not s_prefetch_data) is rejected"
  "t_spf_no_loadwait|spf_add_i32|m|reject|0x165c|readPending:v1@0x1640 writePending:v1@0x1640 readPending:v2@0x164c|s_wait_loadcnt 0 removed"
  "vopd_i32|vopd_i32|-|ok|||fixture (two v_dual_* pairs in the body)"
  "vopd_bitop_i32_gisel|vopd_bitop_i32_gisel|-|ok|||fixture (GlobalISel; v_dual_bitop2_b32)"
  "vopd_lit_i32|vopd_lit_i32|-|ok|||fixture (a v_dual_* pair with an SGPR source)"
  "pfst_add_i32|pfst_add_i32|-|ok|||fixture (a v_dual_* pair and a prefetch next to the store)"
  "t_vopd_no_loadwait|vopd_i32|m|reject|0x1654|readPending:v1@0x1638 readPending:v2@0x1644|s_wait_loadcnt 0 removed: the VOPD pair reads v1 and v2 (its Y half) early"
)

# The vector-class cases: name | body | edits ('-': none; 'sub~OLD~NEW' replaces the first line
# OLD, 'mv~LINE~AFTER' moves the line LINE after the line AFTER; ';' separates edits) | expected
# verdict | expected address (byte offset from the entry) | expected rules | what the case shows
vcases=(
  "v_max_base|max_base|-|ok|||t_max_i16_v_test_imax_sge_v3i16 base (global_load_u16, v_cvt_u32_u16 .l, v_pk_max_i16, global_store_b16, s_wait_loadcnt 0x3/0x2)"
  "v_max_head|max_head|-|ok|||t_max_i16_v_test_imax_sge_v3i16 head"
  "v_cvt_base|cvt_base|-|ok|||t_cvt_f32_ubyte_load_v7i8_to_v7f32 base (global_load_u8, v_cvt_f32_ubyteN, global_store_b128, global_store_b96)"
  "v_cvt_head|cvt_head|-|ok|||t_cvt_f32_ubyte_load_v7i8_to_v7f32 head"
  "v_cvta_base|cvta_base|-|ok|||adapted cvt kernel base (vector address v8 = v0 << 5)"
  "v_cvta_head|cvta_head|-|ok|||adapted cvt kernel head"
  "t_vmax_nowait|max_base|sub~s_wait_loadcnt 0x3~s_nop 0|reject|0x70|readPending:v1@0x3c writePending:v1@0x3c|s_wait_loadcnt 0x3 removed: v_cvt_u32_u16 reads v1 of the first global_load_u16"
  "t_vmax_wait_high|max_base|sub~s_wait_loadcnt 0x2~s_wait_loadcnt 0x3|reject|0x78|readPending:v2@0x48 writePending:v2@0x48|s_wait_loadcnt 0x2 -> 0x3: the second global_load_u16 (v2) may be outstanding"
  "t_vcvt_nowait|cvt_base|sub~s_wait_loadcnt 0x2~s_nop 0|reject|0x5c|readPending:v0@0x34|s_wait_loadcnt 0x2 removed: v_cvt_u32_u16 reads v0 of global_load_u16"
  "t_vcvt_wait_high|cvt_base|sub~s_wait_loadcnt 0x1~s_wait_loadcnt 0x2|reject|0x64|readPending:v1@0x40|s_wait_loadcnt 0x1 -> 0x2: v_cvt_f32_ubyte0 reads v1 of global_load_u8"
  "t_vcvt_store_src|cvt_base|mv~v_cvt_f32_ubyte0_e32 v0, v4~global_store_b128 v8, v[0:3], s[0:1]|reject|0x90|overwriteUncaptured:v0@0x84|v_cvt_f32_ubyte0 v0 moved after global_store_b128 v[0:3]: it writes a data VGPR the store may not have captured"
)

# The bodies (instructions from the kernel label to s_endpgm, comments removed).
vbody() {
  case "$1" in
    max_base) cat <<'EOF'
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_clause 0x1
	s_load_b128 s[4:7], s[0:1], 0x0 nv
	s_load_b64 s[2:3], s[0:1], 0x10 nv
	v_lshlrev_b32_e32 v0, 3, v0
	s_wait_kmcnt 0x0
	s_clause 0x3
	global_load_u16 v1, v0, s[6:7] offset:4
	global_load_u16 v2, v0, s[2:3] offset:4
	global_load_b32 v3, v0, s[6:7]
	global_load_b32 v4, v0, s[2:3]
	s_wait_loadcnt 0x3
	v_cvt_u32_u16_e32 v1, v1.l
	s_wait_loadcnt 0x2
	v_cvt_u32_u16_e32 v2, v2.l
	s_wait_loadcnt 0x0
	v_pk_max_i16 v3, v3, v4
	s_delay_alu instid0(VALU_DEP_2)
	v_pk_max_i16 v1, v1, v2
	s_clause 0x1
	global_store_b32 v0, v3, s[4:5]
	global_store_b16 v0, v1, s[4:5] offset:4
	s_endpgm
EOF
      ;;
    max_head) cat <<'EOF'
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_clause 0x1
	s_load_b128 s[4:7], s[0:1], 0x0 nv
	s_load_b64 s[2:3], s[0:1], 0x10 nv
	v_lshlrev_b32_e32 v0, 3, v0
	s_wait_kmcnt 0x0
	s_clause 0x3
	global_load_u16 v1, v0, s[6:7] offset:4
	global_load_u16 v2, v0, s[2:3] offset:4
	global_load_b32 v3, v0, s[2:3]
	global_load_b32 v4, v0, s[6:7]
	s_wait_loadcnt 0x2
	v_pk_max_i16 v1, v1, v2
	s_wait_loadcnt 0x0
	v_pk_max_i16 v2, v4, v3
	s_clause 0x1
	global_store_b16 v0, v1, s[4:5] offset:4
	global_store_b32 v0, v2, s[4:5]
	s_endpgm
EOF
      ;;
    cvt_base) cat <<'EOF'
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_load_b128 s[0:3], s[0:1], 0x0 nv
	v_dual_mov_b32 v8, 0 :: v_dual_lshlrev_b32 v7, 3, v0
	s_wait_kmcnt 0x0
	s_clause 0x2
	global_load_u16 v0, v7, s[2:3] offset:4
	global_load_u8 v1, v7, s[2:3] offset:6
	global_load_b32 v4, v7, s[2:3]
	s_wait_loadcnt 0x2
	v_cvt_u32_u16_e32 v9, v0.l
	s_wait_loadcnt 0x1
	v_cvt_f32_ubyte0_e32 v6, v1
	s_wait_loadcnt 0x0
	v_cvt_f32_ubyte3_e32 v3, v4
	v_cvt_f32_ubyte2_e32 v2, v4
	v_cvt_f32_ubyte1_e32 v1, v4
	v_cvt_f32_ubyte0_e32 v0, v4
	v_cvt_f32_ubyte1_e32 v5, v9
	v_cvt_f32_ubyte0_e32 v4, v9
	s_clause 0x1
	global_store_b128 v8, v[0:3], s[0:1]
	global_store_b96 v8, v[4:6], s[0:1] offset:16
	s_endpgm
EOF
      ;;
    cvt_head) cat <<'EOF'
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_load_b128 s[0:3], s[0:1], 0x0 nv
	v_dual_lshlrev_b32 v7, 3, v0 :: v_dual_mov_b32 v9, 0
	s_wait_kmcnt 0x0
	s_clause 0x2
	global_load_u8 v0, v7, s[2:3] offset:6
	global_load_b32 v8, v7, s[2:3]
	global_load_u16 v4, v7, s[2:3] offset:4
	s_wait_loadcnt 0x2
	v_cvt_f32_ubyte0_e32 v6, v0
	s_wait_loadcnt 0x1
	v_cvt_f32_ubyte3_e32 v3, v8
	s_wait_loadcnt 0x0
	v_cvt_f32_ubyte1_e32 v5, v4
	v_cvt_f32_ubyte0_e32 v4, v4
	v_cvt_f32_ubyte2_e32 v2, v8
	v_cvt_f32_ubyte1_e32 v1, v8
	v_cvt_f32_ubyte0_e32 v0, v8
	s_clause 0x1
	global_store_b96 v9, v[4:6], s[0:1] offset:16
	global_store_b128 v9, v[0:3], s[0:1]
	s_endpgm
EOF
      ;;
    cvta_base) cat <<'EOF'
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_load_b128 s[0:3], s[0:1], 0x0 nv
	v_dual_lshlrev_b32 v7, 3, v0 :: v_dual_lshlrev_b32 v8, 5, v0
	s_wait_kmcnt 0x0
	s_clause 0x2
	global_load_u16 v1, v7, s[2:3] offset:4
	global_load_u8 v2, v7, s[2:3] offset:6
	global_load_b32 v4, v7, s[2:3]
	s_wait_loadcnt 0x2
	v_cvt_u32_u16_e32 v9, v1.l
	s_wait_loadcnt 0x1
	v_cvt_f32_ubyte0_e32 v6, v2
	s_wait_loadcnt 0x0
	v_cvt_f32_ubyte3_e32 v3, v4
	v_cvt_f32_ubyte2_e32 v2, v4
	v_cvt_f32_ubyte1_e32 v1, v4
	v_cvt_f32_ubyte0_e32 v0, v4
	v_cvt_f32_ubyte1_e32 v5, v9
	v_cvt_f32_ubyte0_e32 v4, v9
	s_clause 0x1
	global_store_b128 v8, v[0:3], s[0:1]
	global_store_b96 v8, v[4:6], s[0:1] offset:16
	s_endpgm
EOF
      ;;
    cvta_head) cat <<'EOF'
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_load_b128 s[0:3], s[0:1], 0x0 nv
	v_dual_lshlrev_b32 v7, 3, v0 :: v_dual_lshlrev_b32 v10, 5, v0
	s_wait_kmcnt 0x0
	s_clause 0x2
	global_load_u8 v4, v7, s[2:3] offset:6
	global_load_b32 v8, v7, s[2:3]
	global_load_u16 v9, v7, s[2:3] offset:4
	s_wait_loadcnt 0x2
	v_cvt_f32_ubyte0_e32 v6, v4
	s_wait_loadcnt 0x1
	v_cvt_f32_ubyte3_e32 v3, v8
	s_wait_loadcnt 0x0
	v_cvt_f32_ubyte1_e32 v5, v9
	v_cvt_f32_ubyte0_e32 v4, v9
	v_cvt_f32_ubyte2_e32 v2, v8
	v_cvt_f32_ubyte1_e32 v1, v8
	v_cvt_f32_ubyte0_e32 v0, v8
	s_clause 0x1
	global_store_b96 v10, v[4:6], s[0:1] offset:16
	global_store_b128 v10, v[0:3], s[0:1]
	s_endpgm
EOF
      ;;
  esac
}

# The original kernel.s of a body (checked when present).
vorig() {
  local pr=/home/nod/.cache/rjtv-pr/pr-252830/kernels ad=/home/nod/.claude/jobs/0fe124a0/tmp/vecB/cvt_adapted
  case "$1" in
    max_base) echo "$pr/t_max_i16_v_test_imax_sge_v3i16/base/O3-sdag/kernel.s t_max_i16_v_test_imax_sge_v3i16" ;;
    max_head) echo "$pr/t_max_i16_v_test_imax_sge_v3i16/head/O3-sdag/kernel.s t_max_i16_v_test_imax_sge_v3i16" ;;
    cvt_base) echo "$pr/t_cvt_f32_ubyte_load_v7i8_to_v7f32/base/O3-sdag/kernel.s t_cvt_f32_ubyte_load_v7i8_to_v7f32" ;;
    cvt_head) echo "$pr/t_cvt_f32_ubyte_load_v7i8_to_v7f32/head/O3-sdag/kernel.s t_cvt_f32_ubyte_load_v7i8_to_v7f32" ;;
    cvta_base) echo "$ad/base/kernel.s t_cvt_f32_ubyte_load_v7i8_to_v7f32" ;;
    cvta_head) echo "$ad/head/kernel.s t_cvt_f32_ubyte_load_v7i8_to_v7f32" ;;
  esac
}

# The body with the edits of a case, as an assembly file of the function `vk`.
vmutate() {
  python3 -I - "$1" "$2" "$3" <<'EOF'
import sys
body, spec, out = sys.argv[1], sys.argv[2], sys.argv[3]
lines = open(body).read().splitlines()
def find(text):
    for i, ln in enumerate(lines):
        if ln.strip() == text:
            return i
    sys.exit(f"vmutate: no line '{text}'")
if spec != "-":
    for ed in spec.split(";"):
        op, a, b = ed.split("~")
        if op == "sub":
            lines[find(a)] = "\t" + b
        elif op == "mv":
            ln = lines.pop(find(a))
            lines.insert(find(b) + 1, ln)
        else:
            sys.exit(f"vmutate: unknown edit '{op}'")
with open(out, "w") as f:
    f.write("\t.text\n\t.globl vk\n\t.p2align 8\n\t.type vk,@function\nvk:\n")
    f.write("\n".join(lines) + "\n.Lvk_end:\n\t.size vk, .Lvk_end-vk\n")
EOF
}

# The words of an assembly file's function as a Lean literal.
vwords() {
  python3 -I scripts/asm_words.py --asm "$1" --kernel "$2" | python3 -I -c \
    'import json,sys; d=json.load(sys.stdin); print("#[" + ", ".join("0x%08X#32" % w for w in d["words"]) + "]")'
}

for fx in add3_i32 add3_i32_O0 pf_add_i32 spf_add_i32 vopd_i32; do
  names=()
  for c in "${cases[@]}"; do
    IFS='|' read -r name fixture src _ <<<"$c"
    if [ "$fixture" = "$fx" ] && [ "$src" = "m" ]; then names+=("$name"); fi
  done
  python3 scripts/mutate.py "fixtures/$fx" "$tmp/$fx" "${names[@]}" >/dev/null ||
    { echo "FAIL: mutate.py fixtures/$fx"; exit 1; }
done

# One Lean file that prints the verdict of every case.
gen="$tmp/run.lean"
{
  echo "import RjLLVM.Timing.Check"
  echo "import RjLLVM.Timing.VecCheck"
  echo "open RjLLVM.Timing"
} >"$gen"
for c in "${cases[@]}"; do
  IFS='|' read -r name fixture src _ <<<"$c"
  if [ "$src" = "-" ]; then hsaco="fixtures/$fixture/kernel.hsaco"; else hsaco="$tmp/$fixture/$name.hsaco"; fi
  line="$(python3 scripts/text_words.py "fixtures/$fixture/kernel.dis" "$hsaco")" ||
    { echo "FAIL $name: text_words.py"; fails=$((fails + 1)); continue; }
  entry="${line%% *}"
  words="${line#* }"
  lean="#[$(echo "$words" | sed 's/ /#32, /g')#32]"
  echo "#eval IO.println (\"$name \" ++ (timing $lean).render $entry)" >>"$gen"
  if ! grep -qF "$lean" RjLLVMTest/Timing.lean; then
    echo "FAIL $name: RjLLVMTest/Timing.lean does not pin the words of this case"
    fails=$((fails + 1))
  fi
done

mkdir -p "$tmp/vec"
for b in max_base max_head cvt_base cvt_head cvta_base cvta_head; do
  vbody "$b" >"$tmp/vec/$b.body"
  read -r of ok <<<"$(vorig "$b")"
  if [ -f "$of" ]; then
    vmutate "$tmp/vec/$b.body" - "$tmp/vec/$b.chk.s" || exit 1
    if [ "$(vwords "$tmp/vec/$b.chk.s" vk)" != "$(vwords "$of" "$ok")" ]; then
      echo "FAIL $b: the body in this script is not the text of $of"
      fails=$((fails + 1))
    fi
  fi
done
for c in "${vcases[@]}"; do
  IFS='|' read -r name body spec _ <<<"$c"
  vmutate "$tmp/vec/$body.body" "$spec" "$tmp/vec/$name.s" ||
    { echo "FAIL $name: vmutate"; fails=$((fails + 1)); continue; }
  lean="$(vwords "$tmp/vec/$name.s" vk)" ||
    { echo "FAIL $name: asm_words.py (the pinned llvm-mc, scripts/llvm-mc.pin)"; fails=$((fails + 1)); continue; }
  echo "#eval IO.println (\"$name \" ++ (vtiming $lean).render 0)" >>"$gen"
  if ! grep -qF "$lean" RjLLVMTest/Timing.lean; then
    echo "FAIL $name: RjLLVMTest/Timing.lean does not pin the words of this case"
    fails=$((fails + 1))
  fi
done

out="$tmp/run.out"
lake env lean "$gen" >"$out" 2>&1 || { echo "FAIL: lean $gen"; cat "$out"; exit 1; }

for c in "${cases[@]}" "${vcases[@]}"; do
  IFS='|' read -r name fixture src want addr rules what <<<"$c"
  got="$(grep "^$name " "$out" | head -n 1)"
  got="${got#"$name "}"
  verdict="${got%% *}"
  ok=1
  if [ "$verdict" != "$want" ]; then
    ok=0
  elif [ "$want" = "reject" ]; then
    rest="${got#reject }"
    at="${rest%% *}"
    if [ "$at" != "$addr" ]; then ok=0; fi
    for r in $rules; do
      case " $rest " in
        *" $r "*) ;;
        *) ok=0 ;;
      esac
    done
  fi
  if [ "$ok" = 1 ]; then
    echo "ok   $name ($what): $got"
    pass=$((pass + 1))
  else
    if [ "$verdict" = "notCovered" ]; then
      echo "FAIL $name ($what): not covered, not a timing result: $got"
    else
      echo "FAIL $name ($what): got '$got', expected $want $addr $rules"
    fi
    fails=$((fails + 1))
  fi
done

echo "test_timing: $pass passed, $fails failed"
[ "$fails" = 0 ]
