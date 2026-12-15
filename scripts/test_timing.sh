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
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
export PATH="$HOME/.elan/bin:$PATH"

LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}" lake build RjLLVM.Timing.Check >/dev/null ||
  { echo "FAIL: lake build RjLLVM.Timing.Check"; exit 1; }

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

out="$tmp/run.out"
lake env lean "$gen" >"$out" 2>&1 || { echo "FAIL: lean $gen"; cat "$out"; exit 1; }

for c in "${cases[@]}"; do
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
