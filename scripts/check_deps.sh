#!/usr/bin/env bash
# The dependency pins: one toolchain, each package resolved once at its pinned revision.
set -euo pipefail
cd "$(dirname "$0")/.."
want_tc='leanprover/lean4:v4.36.0'
[[ "$(cat lean-toolchain)" == "$want_tc" ]] || { echo "lean-toolchain is not $want_tc" >&2; exit 1; }
python3 - <<'PY'
import json, sys
m = json.load(open("lake-manifest.json"))
pins = {
    "lean-rj-isa": "ea059bcf45cbfb0677c8ec49c511c74ddf556864",
    "lean-rj-arith": "afb4a5be4ae515041daaa4c82c920bd57910aabb",
}
names = [p["name"].strip("«»") for p in m["packages"]]
dups = {n for n in names if names.count(n) > 1}
if dups:
    sys.exit(f"packages resolved more than once: {sorted(dups)}")
for p in m["packages"]:
    n = p["name"].strip("«»")
    if n in pins and p["rev"] != pins[n]:
        sys.exit(f"{n} is at {p['rev']}, pinned {pins[n]}")
    if p.get("type") == "git" and len(p["rev"]) != 40:
        sys.exit(f"{n} is not pinned to a full commit: {p['rev']}")
missing = set(pins) | {"lean-nano-llvm"}
missing -= set(names)
if missing:
    sys.exit(f"missing packages: {sorted(missing)}")
print("dependency pins: ok (" + ", ".join(f"{p['name'].strip('«»')}@{p['rev'][:12]}" for p in m["packages"]) + ")")
PY
for d in .lake/packages/*/; do
  tc=$(cat "$d/lean-toolchain" 2>/dev/null || echo "$want_tc")
  [[ "$tc" == "$want_tc" ]] || { echo "$d uses toolchain $tc" >&2; exit 1; }
done
