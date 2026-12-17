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
    "lean-rj-isa": "c28da16afd5c5ac5befbfd16271a709c12c591c3",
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
# The pins that the certificate model (RjLLVM.Strict.ModelVersion.current) names.
import re
sm = open("RjLLVM/Refinement/StrictModel.lean").read()
lean_pins = dict(re.findall(r'\("([\w-]+)", "([0-9a-f]{40})"\)', sm))
revs = {p["name"].strip("«»"): p["rev"] for p in m["packages"]}
if lean_pins != revs:
    sys.exit(f"RjLLVM/Refinement/StrictModel.lean depPins {lean_pins} differ from lake-manifest.json {revs}")
# The standalone script can run from stdin, so it must carry the same pins.
script = open("scripts/verify_amdgpu.py").read()
for constant, package in (("ISA", "lean-rj-isa"), ("MODEL", "lean-rj-arith")):
    if f'{constant} = "{revs[package]}"' not in script.splitlines():
        sys.exit(f"standalone verifier {constant} differs from {package} in lake-manifest.json")
tc = re.search(r'def leanToolchain : String := "([^"]+)"', sm)
if not tc or tc.group(1) != open("lean-toolchain").read().strip():
    sys.exit("RjLLVM/Refinement/StrictModel.lean leanToolchain differs from lean-toolchain")
print("dependency pins: ok (" + ", ".join(f"{p['name'].strip('«»')}@{p['rev'][:12]}" for p in m["packages"]) + ")")
PY
for d in .lake/packages/*/; do
  tc=$(cat "$d/lean-toolchain" 2>/dev/null || echo "$want_tc")
  [[ "$tc" == "$want_tc" ]] || { echo "$d uses toolchain $tc" >&2; exit 1; }
done
