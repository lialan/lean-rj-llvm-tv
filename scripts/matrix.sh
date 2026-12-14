#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
# The regression matrix of the certificate tool (plan §5.2, PR 07; docs/matrix.md).
#
# For each of the six fixtures (fill_i32, add3_i32, add3_i32_O0, xorsub_i32, shlor_i32, madd_i32)
# and each profile (legacy-sync, checked-sync, checked-async) it runs `rjtv prove` on input.ll and
# then `rjtv replay --strict` on the certificate; it does the same for input.raw.ll (opt's raw
# output, with "amdgpu-no-workitem-id-x": the source gate must give UNKNOWN sourceUndefined).
# One run at a time: a generated certificate needs about 25 GB (docs/support.md).
#
# A row passes only if prove gives VERIFIED and the strict replay gives the same verdict. Every
# other verdict (UNKNOWN, unsupported, skipped) counts as not passed. The O0 and O3 rows of
# add3_i32 are separate proofs, each bound to its own code object bytes.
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

for fx in fill_i32 add3_i32 add3_i32_O0 xorsub_i32 shlor_i32 madd_i32; do
  kernel="${fx%_O0}"
  case "$kernel" in
    fill_i32) con=contracts/fill32.json ;;
    add3_i32) con=contracts/add3_32.json ;;
    *)
      con="$work/$kernel.json"
      "$rjtv" contract --source "fixtures/$fx/input.ll" --kernel "$kernel" >"$con" 2>/dev/null ||
        echo "FAIL: rjtv contract $fx"
      ;;
  esac
  for input in input.ll input.raw.ll; do
    src="fixtures/$fx/$input"
    [ -f "$src" ] || continue
    for profile in legacy-sync checked-sync checked-async; do
      tag="$fx.$input.$profile"
      cert="$work/$tag"
      if [ "$no_proof" = 1 ] && [ "$input" = input.ll ]; then
        printf '%s\t%s\t%s\t%s\t-\t-\t-\t-\t-\t-\n' "$fx" "$input" "$profile" "SKIPPED" >>"$rows"
        continue
      fi
      timed "$work/$tag.ptime" "$work/$tag.prove.log" "$rjtv" prove --source "$src" \
        --target "fixtures/$fx/kernel.hsaco" --kernel "$kernel" --contract "$con" \
        --out "$cert" --profile "$profile"
      pexit=$?
      timed "$work/$tag.rtime" "$work/$tag.replay.log" "$rjtv" replay --strict \
        --certificate "$cert" --source "$src" --target "fixtures/$fx/kernel.hsaco"
      rexit=$?
      rline="$(head -n 1 "$work/$tag.replay.log")"
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$fx" "$input" "$profile" "RUN" \
        "$pexit" "$rexit" "$cert" "$(cat "$work/$tag.ptime" 2>/dev/null | tail -n 1)" \
        "$(cat "$work/$tag.rtime" 2>/dev/null | tail -n 1)" "$rline" >>"$rows"
      echo "$fx $input $profile: prove exit $pexit, replay --strict exit $rexit"
    done
  done
done

python3 - "$rows" "$out_md" "$out_json" "$no_proof" "$(git rev-parse HEAD 2>/dev/null)" <<'EOF'
import json, sys, datetime
rows_f, out_md, out_json, no_proof, head = sys.argv[1:6]
V = {0: "VERIFIED", 1: "COUNTEREXAMPLE", 2: "UNKNOWN", 3: "INVALID INPUT"}
rows = []
for line in open(rows_f):
    f = line.rstrip("\n").split("\t")
    fx, inp, prof, mode = f[:4]
    r = {"fixture": fx, "input": inp, "profile": prof}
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
    passed = pexit == 0 and rexit == 0 and matches and prof_ctor in ty
    if inp == "input.ll":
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
             theorem_type=(f"StrictTV3 … {prof_ctor} … ({thm})" if ty else "-"),
             theorem_type_full=ty, library_theorem=thm,
             source_sha256=sha("source"), target_sha256=sha("target"),
             contract_sha256=sha("contract"), certificate_sha256=sha("certificate"),
             axioms=j.get("axioms"), prove_s=secs(pt), prove_peak_gib=peak(pt),
             replay_s=secs(rt), replay_peak_gib=peak(rt), passed=passed, expected=expected)
    rows.append(r)
npass = sum(r["passed"] for r in rows)
nexp = sum(r["expected"] for r in rows)
bad = [r for r in rows if not r["expected"]]
ll = [r for r in rows if r["input"] == "input.ll"]
gate = "MET" if all(r["passed"] for r in ll) and not bad else "NOT MET"
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
md = []
md.append("# Regression matrix (PR 07)\n")
md.append(f"Generated by `scripts/matrix.sh` at {now}, commit `{head[:12]}`"
          + (", NO_PROOF mode (the input.ll rows are skipped)" if no_proof == "1" else "") + ".\n")
md.append("A row passes only if `rjtv prove --profile P` gives VERIFIED with a theorem of type "
          "`StrictTV3 … P …` and `rjtv replay --strict` gives the same verdict. Every other "
          "result counts as not passed. `input.raw.ll` is opt's raw output with "
          "`amdgpu-no-workitem-id-x`: its expected result is UNKNOWN (sourceUndefined), not a pass. "
          "Hashes are the first 12 hex digits of the sha256. Time in seconds, peak memory in GiB "
          "(the largest process of the run).\n")
md.append("| Fixture | Input | Profile | prove | replay --strict | Theorem type | source | target | contract | Cert.lean | prove s / GiB | replay s / GiB | Passed |")
md.append("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in rows:
    if r["status"] == "SKIPPED":
        md.append(f"| `{r['fixture']}` | {r['input']} | {r['profile']} | SKIPPED (NO_PROOF) | - | - | - | - | - | - | - | - | no |")
        continue
    md.append(f"| `{r['fixture']}` | {r['input']} | {r['profile']} | {r['prove']} | {r['replay']} | "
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
json.dump({"commit": head, "generated": now, "no_proof": no_proof == "1", "rows": rows,
           "passed": npass, "expected": nexp, "total": len(rows), "release_gate": gate},
          open(out_json, "w"), indent=2)
print("\n".join(md))
sys.exit(0 if not bad else 1)
EOF
