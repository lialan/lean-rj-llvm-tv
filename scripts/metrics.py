#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Record the cost and the outcome of one validation run (plan section 9).

Usage: scripts/metrics.py [--out FILE] [--skip-build]

Writes a JSON file (default build/metrics.json) with:

* build: wall time and peak memory (max RSS of the child processes) of `lake build`;
* certificates: for each fixture with a certificate, the `rjtv prove` verdict, its level, the
  Lean wall time it records, and the peak memory of the run;
* regression: the counts of `scripts/test_regress.sh` cases by verdict class (exit code) and
  the number of failed cases;
* rjtv tests: the number of passed and failed cases of `scripts/test_rjtv.sh`.

The numbers are measurements of this machine and this run. Compare them across commits to see a
change in cost; a lower pass count or a weaker verdict is a regression, not an improvement.
"""
import argparse
import json
import os
import re
import resource
import shutil
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

CERTS = [
    ("fill_i32", "fixtures/fill_i32", "contracts/fill32.json", []),
    ("add3_i32", "fixtures/add3_i32", "contracts/add3_32.json", []),
    ("add3_i32", "fixtures/add3_i32_O0", "contracts/add3_32.json", []),
]

VERDICTS = {0: "VERIFIED", 1: "COUNTEREXAMPLE", 2: "UNKNOWN", 3: "INVALID INPUT"}


TOKEN_RE = re.compile(r"(x-access-token:|ghs_|gh[pousr]_)[A-Za-z0-9_.\-]+")


def redact(s):
    """Replace GitHub tokens (CI routes git through a job token; lake prints remote URLs)."""
    return TOKEN_RE.sub(lambda m: m.group(1) + "***", s)


def run(cmd, log):
    """Run cmd from ROOT; return (exit code, wall seconds, peak KiB of this child, output)."""
    before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    wall = time.monotonic() - t0
    after = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    out = redact(p.stdout)
    with open(log, "w") as f:
        f.write(out)
    # ru_maxrss of RUSAGE_CHILDREN is the largest child so far; report it only if this run raised
    # it, else report the earlier maximum as an upper bound.
    return p.returncode, wall, max(after, before), out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=os.path.join(ROOT, "build", "metrics.json"))
    ap.add_argument("--skip-build", action="store_true")
    a = ap.parse_args()
    # The logs stay in build/metrics-logs (the workspace is kept between CI runs; the CI job
    # uploads them), not in RUNNER_TEMP, which the runner deletes after the job.
    logs = os.path.join(ROOT, "build", "metrics-logs")
    shutil.rmtree(logs, ignore_errors=True)
    os.makedirs(logs)
    m = {"logs": logs}

    if not a.skip_build:
        rc, wall, peak, _ = run(["bash", "scripts/build_tiered.sh"], os.path.join(logs, "build.log"))
        m["build"] = {"exit": rc, "wall_s": round(wall, 1), "peak_kib": peak}
        if rc != 0:
            m["build"]["status"] = "failed"

    certs = []
    for kernel, fx, contract, extra in CERTS:
        tag = os.path.basename(fx)
        out = os.path.join(logs, "cert-" + tag)
        cmd = ["lake", "exe", "rjtv", "prove", "--source", fx + "/input.ll", "--asm",
               fx + "/kernel.s", "--kernel", kernel, "--contract", contract, "--out", out] + extra
        rc, wall, peak, _ = run(cmd, os.path.join(logs, "prove-" + tag + ".log"))
        e = {"kernel": kernel, "fixture": fx, "exit": rc, "verdict": VERDICTS.get(rc, "?"),
             "wall_s": round(wall, 1), "peak_kib": peak}
        try:
            r = json.load(open(os.path.join(out, "result.json")))
            e["level"] = r.get("level")
            e["lean_wall_ms"] = r.get("lean_wall_ms")
        except (OSError, ValueError):
            e["level"] = None
        certs.append(e)
    m["certificates"] = certs

    rc, wall, peak, txt = run(["bash", "scripts/test_regress.sh"], os.path.join(logs, "regress.log"))
    classes = {}
    for line in txt.splitlines():
        g = re.match(r"^ok\s+\S+ \(exit (\d)", line)
        if g:
            k = VERDICTS.get(int(g.group(1)), "?")
            classes[k] = classes.get(k, 0) + 1
    m["regression"] = {"exit": rc, "wall_s": round(wall, 1), "by_verdict": classes,
                       "failed": len(re.findall(r"^FAIL", txt, re.M))}

    rc, wall, peak, txt = run(["bash", "scripts/test_rjtv.sh"], os.path.join(logs, "rjtv.log"))
    m["rjtv_tests"] = {"exit": rc, "wall_s": round(wall, 1),
                       "passed": len(re.findall(r"^ok ", txt, re.M)),
                       "failed": len(re.findall(r"^FAIL", txt, re.M))}

    os.makedirs(os.path.dirname(a.out), exist_ok=True)
    with open(a.out, "w") as f:
        json.dump(m, f, indent=2)
        f.write("\n")
    print(json.dumps(m, indent=2))
    for name in ("regress.log", "rjtv.log"):
        path = os.path.join(logs, name)
        if os.path.exists(path):
            for line in open(path, errors="replace"):
                if line.startswith("FAIL"):
                    print(f"{name}: {line.rstrip()}")
    bad = (m.get("build", {}).get("exit", 0) != 0 or any(c["exit"] != 0 for c in certs)
           or m["regression"]["exit"] != 0 or m["rjtv_tests"]["exit"] != 0)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
