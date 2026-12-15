#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# The regression matrix of the certificate tool (plan §5.2, PR 07; docs/matrix.md).
#
# For each fixture (the straight-line fixtures fill_i32, add3_i32, add3_i32_O0, xorsub_i32,
# shlor_i32, madd_i32; the kernel classes of docs/support.md: the control-flow fixtures ifelse_i32,
# select_i32, uniform_i32 (a uniform branch on SCC), sum4_i32 (a loop with a constant trip count),
# sum_n_i32 and prod_n_i32 (loops whose trip count is an argument) and the coverage fixtures add_nsw_i32, relu_i32, abs_i32, shlv_i32, minmax_i32,
# ordisj_i32, not_i32, lshrc_i32, some of them with definedness obligations; the vector fixtures
# vmax_v3i16 and vcvt_v7i8 of llvm/llvm-project#252830, whose kernels have other names and whose
# contract is fixtures/NAME/contract.json) and each profile that `rjtv prove` issues (checked-sync, checked-async) it runs `rjtv prove` on
# input.ll and the fixture's kernel.s (`--asm`: the certificate is a `StrictAsm` theorem about the
# instruction words that the pinned llvm-mc gives) and then `rjtv replay --strict` on the
# certificate; it does the same for input.raw.ll
# (opt's raw output, with "amdgpu-no-workitem-id-x": the source gate must give UNKNOWN
# sourceUndefined). One more row per fixture checks that `prove --profile legacy-sync` is refused
# (INVALID INPUT): that profile is accepted only by replay and revalidate of old certificates.
# The cases run in parallel: RJTV_MATRIX_JOBS at a time, by default (MemAvailable in GB) / 8,
# because one generated certificate needs up to about 6 GB (its body facts; there is no ELF
# parse on the assembly path; docs/support.md).
#
# The checked-async row of a vector fixture expects UNKNOWN (openObligation, "checked-sync only";
# AsmClaimV … .checkedAsync is False). An input.raw.ll that is the same file as input.ll (no hint
# removed) has no row: it would repeat the input.ll row.
# A row passes only if prove gives VERIFIED and the strict replay gives the same verdict. Every
# other verdict (UNKNOWN, unsupported, skipped) counts as not passed. The checked-async row of a
# control-flow fixture (ifelse_i32, select_i32, uniform_i32, sum4_i32, sum_n_i32, prod_n_i32) is
# not a pass: its expected result is UNKNOWN
# (openObligation, "no level-2 claim"; AsmClaimCF … .checkedAsync is False), before any Lean run. The O0 and O3 rows of
# add3_i32 are separate proofs, each bound to its own instruction words.
#
# Usage: scripts/matrix.sh [--out FILE.md]   (default build/matrix.md; FILE.json is written too)
# RJTV_MATRIX_NO_PROOF=1: run only the rows without a Lean run (input.raw.ll); the input.ll rows are
# SKIPPED (not passed). The exit code is 0 if every row has its expected result: input.ll VERIFIED
# and replayed (in the NO_PROOF mode: skipped), input.raw.ll UNKNOWN sourceUndefined.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
export PATH="$HOME/.elan/bin:$PATH"

out_md="build/matrix.md"
if [ "${1:-}" = "--out" ] && [ -n "${2:-}" ]; then out_md="$2"; fi
mkdir -p "$(dirname "$out_md")"
out_json="${out_md%.md}.json"
no_proof="${RJTV_MATRIX_NO_PROOF:-0}"

lake build rjtv rjdiff >/dev/null || { echo "FAIL: lake build rjtv rjdiff"; exit 1; }
rjtv="$root/.lake/build/bin/rjtv"

work="$(mktemp -d "${TMPDIR:-/tmp}/rjtv-matrix.XXXXXX")"
trap 'rm -rf "$work"' EXIT
rows="$work/rows.tsv"
: >"$rows"

timed() { # timed <time file> <log> <cmd...>: run, record wall seconds and peak KiB
  local tf="$1" log="$2"
  shift 2
  if [ -x /usr/bin/time ]; then
    /usr/bin/time -f "%e %M" -o "$tf" "$@" >"$log" 2>&1
  else
    local t0=$SECONDS
    "$@" >"$log" 2>&1
    local rc=$?
    echo "$((SECONDS - t0)) -" >"$tf"
    return $rc
  fi
}

cases="$work/cases.tsv"
: >"$cases"
FIXTURES="fill_i32 add3_i32 add3_i32_O0 xorsub_i32 shlor_i32 madd_i32 ifelse_i32 select_i32
  uniform_i32 sum4_i32 sum_n_i32 prod_n_i32 add_nsw_i32 relu_i32 abs_i32 shlv_i32 minmax_i32 ordisj_i32 not_i32 lshrc_i32
  vmax_v3i16 vcvt_v7i8"
for fx in $FIXTURES; do
  kernel="${fx%_O0}"
  case "$kernel" in
    vmax_v3i16) kernel=t_max_i16_v_test_imax_sge_v3i16 ;;
    vcvt_v7i8) kernel=t_cvt_f32_ubyte_load_v7i8_to_v7f32 ;;
  esac
  case "$fx" in
    vmax_v3i16 | vcvt_v7i8) con="fixtures/$fx/contract.json" ;;
    *) case "$kernel" in
    fill_i32) con=contracts/fill32.json ;;
    add3_i32) con=contracts/add3_32.json ;;
    ifelse_i32 | select_i32 | uniform_i32 | sum4_i32 | sum_n_i32 | prod_n_i32)
      con="contracts/$kernel.json" ;;
    *)
      con="$work/$kernel.json"
      "$rjtv" contract --source "fixtures/$fx/input.ll" --kernel "$kernel" >"$con" 2>/dev/null ||
        echo "FAIL: rjtv contract $fx"
      ;;
  esac ;;
  esac
  for input in input.ll input.raw.ll; do
    [ -f "fixtures/$fx/$input" ] || continue
    if [ "$input" = input.raw.ll ] && cmp -s "fixtures/$fx/input.raw.ll" "fixtures/$fx/input.ll"; then
      continue
    fi
    for profile in checked-sync checked-async; do
      printf '%s\t%s\t%s\t%s\t%s\n' "$fx" "$kernel" "$con" "$input" "$profile" >>"$cases"
    done
  done
  printf '%s\t%s\t%s\t%s\t%s\n' "$fx" "$kernel" "$con" input.ll legacy-sync >>"$cases"
done

run_case() { # run_case <fx> <kernel> <contract> <input> <profile>: one row of the matrix
  local fx="$1" kernel="$2" con="$3" input="$4" profile="$5"
  local src="fixtures/$fx/$input" tag="$fx.$input.$profile"
  local cert="$work/$tag" pexit rexit rline
  local cfa=0
  case "$fx:$profile" in
    ifelse_i32:checked-async | select_i32:checked-async | uniform_i32:checked-async | \
      sum4_i32:checked-async | sum_n_i32:checked-async | prod_n_i32:checked-async | \
      vmax_v3i16:checked-async | vcvt_v7i8:checked-async) cfa=1 ;;
  esac
  if [ "$no_proof" = 1 ] && [ "$input" = input.ll ] && [ "$profile" != legacy-sync ] &&
    [ "$cfa" = 0 ]; then
    printf '%s\t%s\t%s\t%s\t-\t-\t-\t-\t-\t-\n' "$fx" "$input" "$profile" "SKIPPED" >>"$rows"
    return
  fi
  timed "$work/$tag.ptime" "$work/$tag.prove.log" "$rjtv" prove --source "$src" \
    --asm "fixtures/$fx/kernel.s" --kernel "$kernel" --contract "$con" \
    --out "$cert" --profile "$profile"
  pexit=$?
  if [ "$profile" = legacy-sync ]; then
    printf '%s\t%s\t%s\t%s\t%s\t-\t-\t%s\t-\t-\n' "$fx" "$input" "$profile" "REFUSED" \
      "$pexit" "$(tail -n 1 "$work/$tag.ptime" 2>/dev/null)" >>"$rows"
    echo "$fx $input $profile: prove exit $pexit (refusal expected)"
    return
  fi
  timed "$work/$tag.rtime" "$work/$tag.replay.log" "$rjtv" replay --strict \
    --certificate "$cert" --source "$src" --asm "fixtures/$fx/kernel.s"
  rexit=$?
  rline="$(head -n 1 "$work/$tag.replay.log")"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$fx" "$input" "$profile" "RUN" \
    "$pexit" "$rexit" "$cert" "$(tail -n 1 "$work/$tag.ptime" 2>/dev/null)" \
    "$(tail -n 1 "$work/$tag.rtime" 2>/dev/null)" "$rline" >>"$rows"
  echo "$fx $input $profile: prove exit $pexit, replay --strict exit $rexit"
}

avail_gb=$(awk '/MemAvailable/ { print int($2 / 1048576) }' /proc/meminfo)
jobs="${RJTV_MATRIX_JOBS:-$((avail_gb / 8))}"
[ "$jobs" -ge 1 ] 2>/dev/null || jobs=1
echo "matrix: $(wc -l <"$cases") cases, $jobs at a time"
m_t0=$SECONDS
while IFS=$'\t' read -r fx kernel con input profile; do
  while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do wait -n; done
  run_case "$fx" "$kernel" "$con" "$input" "$profile" &
done <"$cases"
wait
echo "matrix: wall $((SECONDS - m_t0)) s"

paths=('*.lean' scripts lean-toolchain lake-manifest.json)
changes=""
if ! git diff --quiet HEAD -- "${paths[@]}"; then
  changes=$(git diff --binary HEAD -- "${paths[@]}" | sha256sum | cut -d' ' -f1)
fi
python3 - "$rows" "$out_md" "$out_json" "$no_proof" "$(git rev-parse HEAD 2>/dev/null)" "$changes" <<'EOF'
CF = {"ifelse_i32", "select_i32", "uniform_i32", "sum4_i32", "sum_n_i32", "prod_n_i32"}
VEC = {"vmax_v3i16", "vcvt_v7i8"}
import json, sys, datetime
rows_f, out_md, out_json, no_proof, head, changes = sys.argv[1:]
V = {0: "VERIFIED", 1: "COUNTEREXAMPLE", 2: "UNKNOWN", 3: "INVALID INPUT"}
rows = []
for line in open(rows_f):
    f = line.rstrip("\n").split("\t")
    fx, inp, prof, mode = f[:4]
    r = {"fixture": fx, "input": inp, "profile": prof}
    if mode == "REFUSED":
        pexit = int(f[4])
        r.update(status="REFUSED", prove=V.get(pexit, "?"), replay="-", passed=False,
                 prove_s=(f[7].split() or ["-"])[0], expected=pexit == 3)
        rows.append(r)
        continue
    if mode == "SKIPPED":
        r.update(status="SKIPPED", prove="SKIPPED (NO_PROOF)", replay="-", passed=False)
        r["expected"] = True
        rows.append(r)
        continue
    pexit, rexit, cert = int(f[4]), int(f[5]), f[6]
    pt, rt, rline = f[7], f[8], f[9]
    try:
        j = json.load(open(cert + "/result.json"))
    except (OSError, ValueError):
        j = {}
    reason = (j.get("reason") or {}).get("kind")
    detail = (j.get("reason") or {}).get("detail", "")
    lvl = j.get("level")
    prove = j.get("verdict", V.get(pexit, "?")) + (f" {lvl}" if lvl else "") + \
        (f" ({reason})" if reason else "")
    matches = "matches the recorded verdict" in rline
    replay = V.get(rexit, "?") + (" (matches)" if matches else "")
    ins = j.get("inputs") or {}
    sha = lambda k: ((ins.get(k) or {}).get("sha256") or "-")[:12]
    ty = j.get("theorem_type") or ""
    prof_ctor = {"legacy-sync": ".legacySync", "checked-sync": ".checkedSync",
                 "checked-async": ".checkedAsync"}[prof]
    thm = j.get("library_theorem") or "-"
    vec = r["fixture"] in VEC
    cty, ety = ("StrictAsmV", "VAbiEntry") if vec else ("StrictAsm", "AbiEntry")
    passed = pexit == 0 and rexit == 0 and matches and prof_ctor in ty and \
        ty.startswith(cty + " ") and lvl == "tv2" and j.get("certificate_type") == cty and \
        j.get("entry_assumption") == ety and j.get("profile") == prof
    cfa = r["fixture"] in CF and prof == "checked-async"
    vfa = vec and prof == "checked-async"
    r["kernel_class"] = j.get("kernel_class")
    r["pre"] = len((j.get("contract") or {}).get("pre") or [])
    if inp == "input.ll" and cfa:
        # no level-2 claim for the control-flow class: UNKNOWN, never VERIFIED
        expected = pexit == 2 and reason == "openObligation" and "no level-2" in detail
    elif inp == "input.ll" and vfa:
        # no level-2 claim for the vector class: UNKNOWN, never VERIFIED
        expected = pexit == 2 and reason == "openObligation" and "checked-sync only" in detail
    elif inp == "input.ll":
        expected = passed
    else:
        expected = pexit == 2 and reason == "sourceUndefined" and rexit == 2 and matches
    def secs(t):
        p = t.split()
        return p[0] if p else "-"
    def peak(t):
        p = t.split()
        return f"{int(p[1]) / 1048576:.1f}" if len(p) > 1 and p[1].isdigit() else "-"
    r.update(status="RUN", prove=prove, replay=replay, reason=reason, detail=detail,
             theorem_type=(f"{cty} … {prof_ctor} … ({thm})" if ty else "-"),
             theorem_type_full=ty, library_theorem=thm,
             source_sha256=sha("source"), target_sha256=sha("target"),
             contract_sha256=sha("contract"), certificate_sha256=sha("certificate"),
             axioms=j.get("axioms"), prove_s=secs(pt), prove_peak_gib=peak(pt),
             replay_s=secs(rt), replay_peak_gib=peak(rt), passed=passed, expected=expected)
    rows.append(r)
FX = ["fill_i32", "add3_i32", "add3_i32_O0", "xorsub_i32", "shlor_i32", "madd_i32",
      "ifelse_i32", "select_i32", "uniform_i32", "sum4_i32", "sum_n_i32", "prod_n_i32",
      "add_nsw_i32", "relu_i32", "abs_i32", "shlv_i32", "minmax_i32",
      "ordisj_i32", "not_i32", "lshrc_i32", "vmax_v3i16", "vcvt_v7i8"]
PR = ["checked-sync", "checked-async", "legacy-sync"]
rows.sort(key=lambda r: (FX.index(r["fixture"]), r["input"], PR.index(r["profile"])))
npass = sum(r["passed"] for r in rows)
nexp = sum(r["expected"] for r in rows)
bad = [r for r in rows if not r["expected"]]
ll = [r for r in rows if r["input"] == "input.ll" and r["status"] != "REFUSED"
      and not ((r["fixture"] in CF or r["fixture"] in VEC) and r["profile"] == "checked-async")]
gate = "MET" if all(r["passed"] for r in ll) and not bad else "NOT MET"
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
md = []
md.append("# Regression matrix (PR 07)\n")
md.append(f"Generated by `scripts/matrix.sh` at {now}, commit `{head[:12]}`"
          + (f", local source and script diff `{changes}` (SHA-256)" if changes else "")
          + (", NO_PROOF mode (the input.ll rows are skipped)" if no_proof == "1" else "") + ".\n")
md.append("A row passes only if `rjtv prove --profile P` gives VERIFIED with a theorem of type "
          "`StrictAsm … P …` (the source text and the instruction words of kernel.s) and "
          "`rjtv replay --strict` gives the same verdict. Every other "
          "result counts as not passed. `input.raw.ll` is opt's raw output with "
          "`amdgpu-no-workitem-id-x`: its expected result is UNKNOWN (sourceUndefined), not a pass. "
          "A `legacy-sync` row checks that prove refuses that profile (INVALID INPUT). "
          "The checked-async row of a control-flow fixture (`ifelse_i32`, `select_i32`, "
          "`uniform_i32`, `sum4_i32`, `sum_n_i32`, `prod_n_i32`) expects "
          "UNKNOWN (openObligation): the control-flow class has no level-2 claim. The same holds "
          "for the vector fixtures (`vmax_v3i16`, `vcvt_v7i8`; theorem type `StrictAsmV`, entry "
          "`VAbiEntry`): checked-sync only. An `input.raw.ll` equal to `input.ll` has no row. "
          "Class: the kernel class of `result.json` (`straight`, `obligations` with the number of "
          "obligations in the contract's `pre`, `controlFlow`, `vector`). "
          "Hashes are the first 12 hex digits of the sha256. Time in seconds, peak memory in GiB "
          "(the largest process of the run).\n")
md.append("| Fixture | Input | Profile | Class | prove | replay --strict | Theorem type | source | kernel.s | contract | Cert.lean | prove s / GiB | replay s / GiB | Passed |")
md.append("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in rows:
    if r["status"] == "REFUSED":
        md.append(f"| `{r['fixture']}` | {r['input']} | {r['profile']} | - | {r['prove']} (refused, as "
                  f"expected) | - | - | - | - | - | - | {r['prove_s']} / - | - | "
                  f"{'expected' if r['expected'] else 'NOT expected'} |")
        continue
    if r["status"] == "SKIPPED":
        md.append(f"| `{r['fixture']}` | {r['input']} | {r['profile']} | - | SKIPPED (NO_PROOF) | - | - | - | - | - | - | - | - | no |")
        continue
    kc = r.get("kernel_class") or "-"
    if kc == "obligations":
        kc += f" ({r['pre']})"
    md.append(f"| `{r['fixture']}` | {r['input']} | {r['profile']} | {kc} | {r['prove']} | {r['replay']} | "
              f"`{r['theorem_type']}` | `{r['source_sha256']}` | `{r['target_sha256']}` | "
              f"`{r['contract_sha256']}` | `{r['certificate_sha256']}` | "
              f"{r['prove_s']} / {r['prove_peak_gib']} | {r['replay_s']} / {r['replay_peak_gib']} | "
              f"{'yes' if r['passed'] else 'no'} |")
md.append("")
md.append(f"Passed: {npass} of {len(rows)} rows. Rows with the expected result: {nexp} of {len(rows)}.")
md.append(f"Release gate of the matrix (every input.ll row passed, every row as expected): **{gate}**.")
if bad:
    md.append("")
    md.append("Rows without the expected result:")
    for r in bad:
        md.append(f"* `{r['fixture']}` {r['input']} {r['profile']}: {r.get('prove')}; {r.get('detail', '')}")
md.append("")
open(out_md, "w").write("\n".join(md))
json.dump({"commit": head, "diff_sha256": changes or None, "generated": now, "no_proof": no_proof == "1", "rows": rows,
           "passed": npass, "expected": nexp, "total": len(rows), "release_gate": gate},
          open(out_json, "w"), indent=2)
print("\n".join(md))
sys.exit(0 if not bad else 1)
EOF
