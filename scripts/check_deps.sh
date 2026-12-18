#!/usr/bin/env bash
# The dependency pins: one toolchain, each package resolved once at its pinned revision.
set -euo pipefail
cd "$(dirname "$0")/.."
want_tc='leanprover/lean4:v4.37.0'
[[ "$(cat lean-toolchain)" == "$want_tc" ]] || { echo "lean-toolchain is not $want_tc" >&2; exit 1; }
[[ "$(lean --githash)" == 8ace68f13a4e75a6379035dc8cb6366221ca8c1d ]] || { echo "unexpected Lean compiler" >&2; exit 1; }
python3 - <<'PY'
import json, re, sys
m = json.load(open("lake-manifest.json"))
pins = {
    "lean-nano-llvm": "a1d0fe2d7319ab3f019147e8b1c8725bb1539902",
    "lean-rj-isa": "df48e50f28ea5918a2f0ab9ca2ba85c1d7ee62c5",
    "lean-rj-arith": "30ccaa4bfec9b91752ea7ec1a473c90ba8d68914",
}
names = [p["name"].strip("«»") for p in m["packages"]]
dups = {n for n in names if names.count(n) > 1}
if dups:
    sys.exit(f"packages resolved more than once: {sorted(dups)}")
if m["name"].strip("«»") != "lean-rj-llvm-tv" or set(names) != set(pins):
    sys.exit(f"unexpected Lake package graph: {names}")
for p in m["packages"]:
    n = p["name"].strip("«»")
    if (p["type"] != "git" or p["url"] != f"git@github.com:lialan/{n}.git"
            or p["inherited"] != (n == "lean-rj-arith")
            or p["rev"] != pins[n] or p["inputRev"] != pins[n]
            or not re.fullmatch("[0-9a-f]{40}", p["rev"])):
        sys.exit(f"unexpected dependency for {n}: {p}")
# The pins that the certificate model (RjLLVM.Strict.ModelVersion.current) names.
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
# Materialize the locked checkouts on a cold runner before inspecting them.
lake env lean --version
python3 - <<'PY'
import json, subprocess, sys
from pathlib import Path
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = Path(".lake/packages") / p["name"].strip("«»")
    if (d / "lean-toolchain").read_bytes() != Path("lean-toolchain").read_bytes():
        sys.exit(f"{d} has a different toolchain")
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=d, text=True).strip() != p["rev"]:
        sys.exit(f"{d} is not at {p['rev']}")
PY
