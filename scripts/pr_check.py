#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check an LLVM pull request: prove the code of the base compiler and of the patched compiler.

usage: pr_check.py (--pr N | --base REV --head REV) [--work DIR] [--configs C,...]
                   [--only NAME,...] [--jobs N] [--prove-jobs N] [--levels 1,2] [--no-prove]

The script runs without decisions of its own. It runs these steps in order, and it records the
wall time of each step in `report.json` and `report.md` (in `<work>/pr-<N>/`):

1. `tools`: `lake build rjtv rjdiff`.
2. `fetch`: the LLVM source clone (`<work>/llvm-src`; made once with `git clone`, with
   `--reference-if-able $RJTV_PR_LLVM_REF`, default `$HOME/llvm-project`) fetches the main branch
   and `pull/<N>/head`. The head is the last commit of the pull request. The base is the merge
   base of the head and the branch that the pull request targets (`gh pr view`, else `main`).
3. `build-base`, `build-head`: one build tree (`<work>/llvm-build`: Release, assertions on,
   target AMDGPU, ccache when it is installed) builds `opt`, `llc` and `llvm-objdump` at the
   base, then at the head. The binaries go to `<work>/bin-<sha>`; a later run with the same
   commit does not build again.
4. `compile`: the kernels of `scripts/coverage.py` (`corpus()`, elementwise i32 kernels) and the
   `.ll` files of `--kernels DIR`. The base `opt -O3` makes one IR file for each kernel; the base
   and the head `llc` compile the same IR file in each configuration (default: the four of
   `coverage.py`). `ld.lld -shared` links each object.
5. `diff`: a code object is changed when the words of its kernel symbol differ between the base
   and the head. A compiler failure on one side only is a finding.
6. `prove`: for each changed code object and each side: `rjtv contract`, `rjtv prove` at level 1
   (`--profile checked-sync`) and at level 2 (the default `checked-async`), with `--asm
   kernel.s` (the proof binds the assembly file, not the ELF code object), and `rjdiff` on
   `kernel.hsaco` (a test, not a proof). `--prove-jobs` runs at the same time (one run needs
   about 3.5 GB).
7. `report`: a row for each changed code object, the verdicts of both sides.

Findings (exit code 1):
* `MISCOMPILE`: on the head side, `rjtv prove` or `rjdiff` gives COUNTEREXAMPLE.
* `CRASH`: the head compiler fails on a kernel that the base compiler compiles.
Other results (exit code 0): `VERIFIED` on the head side at a level; `LOSS`: VERIFIED on the base
side and not on the head side (the patched code is outside the supported class); `UNKNOWN` on
both sides. Exit code 2: the script itself failed (a tool, the fetch, the build).

Environment: RJTV_PR_WORK (default `$HOME/.cache/rjtv-pr`), RJTV_PR_LLVM_URL (default
https://github.com/llvm/llvm-project.git), RJTV_PR_LLVM_REF, RJTV_PR_BUILD_JOBS (default: the
number of cores), LLD (default /opt/rocm/llvm/bin/ld.lld), RJTV, RJDIFF (default
.lake/build/bin/).
"""
import argparse
import concurrent.futures
import json
import os
import pathlib
import re
import shutil
import struct
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import coverage  # noqa: E402
import gen_ew_launch  # noqa: E402

LLD = os.environ.get("LLD", "/opt/rocm/llvm/bin/ld.lld")
RJTV = os.environ.get("RJTV", str(ROOT / ".lake/build/bin/rjtv"))
RJDIFF = os.environ.get("RJDIFF", str(ROOT / ".lake/build/bin/rjdiff"))
TOOLS = ["opt", "llc", "llvm-objdump"]
VERDICT = {0: "VERIFIED", 1: "COUNTEREXAMPLE", 2: "UNKNOWN", 3: "INVALID INPUT"}


class Fail(Exception):
    pass


def sh(cmd, cwd=None, log=None, check=True):
    """Run a command. With `log`, the output goes to that file."""
    if log is not None:
        with open(log, "a") as f:
            f.write(f"$ {' '.join(map(str, cmd))}\n")
            f.flush()
            p = subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT)
        out = ""
    else:
        p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
        out = p.stdout
    if check and p.returncode != 0:
        msg = p.stderr.strip()[:400] if log is None else f"see {log}"
        raise Fail(f"{' '.join(map(str, cmd))}: exit {p.returncode}: {msg}")
    return out if check else (p.returncode, out, "" if log else p.stderr)


class Clock:
    def __init__(self):
        self.steps = []

    def step(self, name):
        clock = self

        class S:
            def __enter__(self):
                self.t = time.monotonic()
                print(f"[pr_check] {name} ...", flush=True)

            def __exit__(self, *exc):
                dt = round(time.monotonic() - self.t, 1)
                clock.steps.append({"step": name, "wall_s": dt, "ok": exc[0] is None})
                print(f"[pr_check] {name}: {dt} s", flush=True)
        return S()


# ---------------------------------------------------------------------------------------------
# Fetch and build

def resolve(args, src, logs):
    url = os.environ.get("RJTV_PR_LLVM_URL", "https://github.com/llvm/llvm-project.git")
    if not (src / ".git").exists():
        ref = os.environ.get("RJTV_PR_LLVM_REF", str(pathlib.Path.home() / "llvm-project"))
        sh(["git", "clone", "--no-checkout", "--reference-if-able", ref, url, str(src)],
           log=logs / "fetch.log")
    if args.pr is None:
        sh(["git", "-C", src, "fetch", "origin", args.base, args.head], log=logs / "fetch.log",
           check=False)
        base = sh(["git", "-C", src, "rev-parse", args.base + "^{commit}"]).strip()
        head = sh(["git", "-C", src, "rev-parse", args.head + "^{commit}"]).strip()
        return base, head, {}
    target = "main"
    meta = {}
    if shutil.which("gh"):
        r = sh(["gh", "pr", "view", str(args.pr), "--repo", "llvm/llvm-project", "--json",
                "baseRefName,headRefOid,title,state,url"], check=False)
        if r[0] == 0:
            meta = json.loads(r[1])
            target = meta["baseRefName"]
    sh(["git", "-C", src, "fetch", "origin",
        f"+refs/heads/{target}:refs/rjtv/target-{args.pr}",
        f"+refs/pull/{args.pr}/head:refs/rjtv/pr-{args.pr}"], log=logs / "fetch.log")
    head = sh(["git", "-C", src, "rev-parse", f"refs/rjtv/pr-{args.pr}"]).strip()
    base = sh(["git", "-C", src, "merge-base", head, f"refs/rjtv/target-{args.pr}"]).strip()
    if meta.get("headRefOid") and meta["headRefOid"] != head:
        raise Fail(f"gh reports head {meta['headRefOid']}, the fetch gives {head}")
    return base, head, meta


def build(src, bld, work, sha, logs, tag):
    out = work / f"bin-{sha[:12]}"
    if all((out / t).exists() for t in TOOLS):
        return out, True
    log = logs / f"build-{tag}.log"
    sh(["git", "-C", src, "checkout", "--force", "--detach", sha], log=log)
    if not (bld / "build.ninja").exists():
        cfg = ["cmake", "-G", "Ninja", "-S", src / "llvm", "-B", bld,
               "-DCMAKE_BUILD_TYPE=Release", "-DLLVM_ENABLE_ASSERTIONS=ON",
               "-DLLVM_TARGETS_TO_BUILD=AMDGPU", "-DLLVM_ENABLE_PROJECTS=",
               "-DLLVM_INCLUDE_TESTS=OFF", "-DLLVM_INCLUDE_BENCHMARKS=OFF",
               "-DLLVM_INCLUDE_EXAMPLES=OFF", "-DLLVM_PARALLEL_LINK_JOBS=4"]
        if shutil.which("clang") and shutil.which("clang++"):
            cfg += ["-DCMAKE_C_COMPILER=clang", "-DCMAKE_CXX_COMPILER=clang++"]
        if shutil.which("ld.lld"):
            cfg += ["-DLLVM_USE_LINKER=lld"]
        if shutil.which("ccache"):
            cfg += ["-DLLVM_CCACHE_BUILD=ON"]
        sh(cfg, log=log)
    jobs = os.environ.get("RJTV_PR_BUILD_JOBS", str(os.cpu_count()))
    sh(["ninja", "-C", bld, "-j", jobs, *TOOLS], log=log)
    tmp = out.with_suffix(".tmp")
    shutil.rmtree(tmp, ignore_errors=True)
    tmp.mkdir(parents=True)
    for t in TOOLS:
        shutil.copy2(bld / "bin" / t, tmp / t)
    tmp.rename(out)
    return out, False


# ---------------------------------------------------------------------------------------------
# Compile and compare

def kernel_words(hsaco):
    """The words of the one kernel symbol, or None."""
    data = hsaco.read_bytes()
    loads, _notes, syms = gen_ew_launch.read_elf(data)
    kds = [s for s, _v, _ in syms if s.endswith(".kd")]
    if len(kds) != 1:
        return None
    kernel = kds[0][:-3]
    funcs = [(v, size) for s, v, size in syms if s == kernel]
    if not funcs:
        return None
    entry, size = funcs[0]
    return list(struct.unpack_from(f"<{size // 4}I", data,
                                   gen_ew_launch.file_offset(loads, entry)))


def compile_side(d, binp, tag, flags):
    c = d / tag
    c.mkdir(parents=True, exist_ok=True)
    tgt = coverage.TGT
    rc, _, err = sh([binp / "llc", *tgt, *flags, str(d.parent / "input.ll"), "-o", "kernel.s"],
                    cwd=c, check=False)
    if rc != 0:
        return {"error": f"llc -S exit {rc}: {err.strip()[:300]}"}
    rc, _, err = sh([binp / "llc", *tgt, *flags, "-filetype=obj", str(d.parent / "input.ll"),
                     "-o", "kernel.o"], cwd=c, check=False)
    if rc != 0:
        return {"error": f"llc exit {rc}: {err.strip()[:300]}"}
    sh([LLD, "-shared", "kernel.o", "-o", "kernel.hsaco"], cwd=c)
    (c / "kernel.dis").write_text(
        sh([binp / "llvm-objdump", "-d", "--mcpu=gfx1250", "kernel.hsaco"], cwd=c))
    return {"words": kernel_words(c / "kernel.hsaco")}


def dedup_features(path):
    """Remove repeated entries of each "target-features" list. `opt -mattr=+wavefrontsize32`
    appends the feature again when the source already has it, and rjtv refuses the repeated list."""
    def fix(m):
        seen = []
        for f in m.group(1).split(","):
            if f not in seen:
                seen.append(f)
        return '"target-features"="' + ",".join(seen) + '"'
    path.write_text(re.sub(r'"target-features"="([^"]*)"', fix, path.read_text()))


def extra_kernel(path):
    """An extra kernel of `--kernels`: (name, text), the name taken from its amdgpu_kernel definition."""
    text = path.read_text()
    m = re.search(r"define\s[^@]*amdgpu_kernel\s[^@]*@([\w.$-]+)\s*\(", text)
    if not m:
        raise Fail(f"{path}: no amdgpu_kernel definition")
    return (m.group(1), text)


def one_kernel(kdir, name, text, base_bin, head_bin, cfgs):
    d = kdir / name
    d.mkdir(parents=True, exist_ok=True)
    (d / "source.ll").write_text(text)
    try:
        sh([base_bin / "opt", *coverage.TGT, "-O3", "-S", "source.ll", "-o", "input.raw.ll"],
           cwd=d)
        dedup_features(d / "input.raw.ll")
        sh([sys.executable, str(ROOT / "scripts/strip_abi_hints.py"), "input.raw.ll",
            "input.ll"], cwd=d)
    except Fail as e:
        return [{"kernel": name, "config": f"{o}-{s}", "ir_error": str(e)} for o, s, _ in cfgs]
    out = []
    for o, s, flags in cfgs:
        cfg = f"{o}-{s}"
        b = compile_side(d / "base", base_bin, cfg, flags)
        h = compile_side(d / "head", head_bin, cfg, flags)
        rec = {"kernel": name, "config": cfg, "dir": str(d)}
        if "error" in b or "error" in h:
            rec["base_error"], rec["head_error"] = b.get("error"), h.get("error")
            rec["changed"] = ("error" in b) != ("error" in h)
        else:
            rec["changed"] = b["words"] != h["words"]
            rec["base_words"], rec["head_words"] = len(b["words"] or []), len(h["words"] or [])
        out.append(rec)
    return out


# ---------------------------------------------------------------------------------------------
# Kernels from the tests of the pull request

DEFINE = re.compile(r"^define\s+(.*?)@([\w.$-]+)\((.*)\)(.*)\{\s*$")
PARAM = re.compile(r"^i32((?:\s+(?:inreg|noundef|signext|zeroext))*)\s+(%[\w.$-]+)$")


def wrap_function(fname, ret, params, body, decls):
    """An elementwise kernel that calls the function (the template of coverage.kernel_text), or
    the reason that the function is not of the supported shape."""
    if not re.search(r"(^|\s)i32\s*$", ret.strip()) or "<" in ret:
        return None, "return type is not i32"
    if params.strip() == "":
        return None, "no parameter"
    ps = []
    for q in [x.strip() for x in params.split(",")]:
        m = PARAM.match(q)
        if not m:
            return None, "a parameter is not i32"
        ps.append(("inreg" in m.group(1), m.group(2)))
    if len(ps) > 3:
        return None, "more than 3 parameters"
    text = "\n".join(body)
    for c in re.findall(r"call[^@]*@([\w.$-]+)", text):
        if not c.startswith("llvm."):
            return None, "a call of a function that is not an intrinsic"
    if re.search(r"@(?!llvm\.)[\w.$-]+", text.replace(f"@{fname}", "")):
        return None, "a global value"
    if re.search(r"![\w.]+", text):
        return None, "metadata"
    lanes = [n for r, n in ps if not r]
    unif = [n for r, n in ps if r]
    if len(lanes) > 2:
        unif = lanes[2:] + unif
        lanes = lanes[:2]
    if len(unif) > 1:
        return None, "more than one uniform parameter"
    args = dict(zip(lanes, ["%x", "%y"]))
    args.update(zip(unif, ["%s"]))
    callee = "f." + re.sub(r"[^\w]", "_", fname)
    sig = ", ".join(f"i32 {n}" for _r, n in ps)
    call = ", ".join(f"i32 {args[n]}" for _r, n in ps)
    used = set(re.findall(r"@(llvm\.[\w.]+)", text))
    ds = [d for name, d in decls.items() if name in used]
    fn = f"define internal i32 @{callee}({sig}) #0 {{\n" + "\n".join(body) + "\n}\n"
    return (fn, f"%r = call i32 @{callee}({call})", ds), None


def kernel_as_is(name, fname, head_line, body, decls):
    """A kernel of the test as its own module (renamed, attribute groups removed), or the
    reason that it is not used."""
    text = "\n".join(body)
    for c in re.findall(r"call[^@]*@([\w.$-]+)", text):
        if not c.startswith("llvm."):
            return None, "kernel: a call of a function that is not an intrinsic"
    if re.search(r"@(?!llvm\.)[\w.$-]+", text):
        return None, "kernel: a global value"
    if re.search(r"![\w.]+", text):
        return None, "kernel: metadata"
    head_line = re.sub(r"\s#\d+(?=\s*\{)", "", head_line).replace(f"@{fname}(", f"@{name}(", 1)
    used = set(re.findall(r"@(llvm\.[\w.]+)", text))
    ds = [d for n, d in decls.items() if n in used]
    return (f'target datalayout = "{coverage.DL}"\ntarget triple = "amdgcn-amd-amdhsa"\n\n'
            + "\n".join(ds) + "\n\n" + head_line + "\n" + text + "\n}\n"), None


def kernel_of(name, wrapped):
    fn, call, ds = wrapped
    k = coverage.kernel_text(name, call)
    extra = [d for d in ds if d not in k]
    return k + "\n" + fn + "\n" + "\n".join(extra) + "\nattributes #0 = { alwaysinline }\n"


def pr_test_kernels(src, base, head):
    files = sh(["git", "-C", src, "diff", "--name-only", base, head, "--",
                "llvm/test/CodeGen/AMDGPU/*.ll", "llvm/test/CodeGen/AMDGPU/**/*.ll"]).split()
    out, stats = [], {}
    for path in files:
        rc, text, _ = sh(["git", "-C", src, "show", f"{head}:{path}"], check=False)
        if rc != 0:
            continue
        lines = text.splitlines()
        decls = {}
        for ln in lines:
            m = re.match(r"^declare\s.*@(llvm\.[\w.]+)\(", ln)
            if m:
                decls[m.group(1)] = re.sub(r"\s#\d+\s*$", "", ln.strip())
        stem = re.sub(r"[^\w]", "_", pathlib.Path(path).stem)
        i = 0
        while i < len(lines):
            m = DEFINE.match(lines[i])
            if not m:
                i += 1
                continue
            j = i + 1
            while j < len(lines) and lines[j].rstrip() != "}":
                j += 1
            kname = "t_" + stem + "_" + re.sub(r"[^\w]", "_", m.group(2))
            if "amdgpu_kernel" in m.group(1):
                k, why = kernel_as_is(kname, m.group(2), lines[i], lines[i + 1:j], decls)
                stats[why or "kernel: accepted"] = stats.get(why or "kernel: accepted", 0) + 1
                if k:
                    out.append((kname, k))
                i = j + 1
                continue
            ret = re.sub(r"\b(amdgpu_\w+|internal|dso_local|noundef|signext|zeroext|"
                         r"inreg|private|hidden|local_unnamed_addr)\b", "", m.group(1))
            w, why = wrap_function(m.group(2), ret, m.group(3), lines[i + 1:j], decls)
            stats[why or "accepted"] = stats.get(why or "accepted", 0) + 1
            if w:
                out.append((kname, kernel_of(kname, w)))
            i = j + 1
    return out, {"files": files, "functions": stats}


# ---------------------------------------------------------------------------------------------
# Prove

def prove_side(rec, side, levels):
    d = pathlib.Path(rec["dir"])
    c = d / side / rec["config"]
    name = rec["kernel"]
    res = {}
    t = time.monotonic()
    rc, out, err = sh([RJTV, "contract", "--source", d / "input.ll", "--kernel", name],
                      cwd=ROOT, check=False)
    if rc != 0:
        return {"contract": f"exit {rc}: {(out + err).strip()[:200]}"}
    (c / "contract.json").write_text(out)
    # The proof binds the assembly file (`--asm kernel.s`, assembled by the pinned llvm-mc): the
    # ELF code object is not proved. rjdiff is a test, not a proof: it runs the code object.
    tail = ["--kernel", name, "--contract", c / "contract.json"]
    proof = ["--source", d / "input.ll", "--asm", c / "kernel.s", *tail]
    common = ["--source", d / "input.ll", "--target", c / "kernel.hsaco", *tail]
    for lv in levels:
        prof = ["--profile", "checked-sync"] if lv == 1 else []
        t1 = time.monotonic()
        rc, out, err = sh([RJTV, "prove", *proof, "--out", c / f"level{lv}", *prof], cwd=ROOT,
                          check=False)
        line = (out.strip().splitlines() or [""])[-1] if rc == 0 else (err or out).strip()
        res[f"level{lv}"] = {"verdict": VERDICT.get(rc, f"exit {rc}"), "line": line[:300],
                             "wall_s": round(time.monotonic() - t1, 1)}
    t1 = time.monotonic()
    rc, out, err = sh([RJDIFF, *common, "--out", c / "diff"], cwd=ROOT, check=False)
    res["rjdiff"] = {"verdict": VERDICT.get(rc, f"exit {rc}"),
                     "line": (err or out).strip().splitlines()[-1:][0][:300] if (err or out).strip()
                     else "", "wall_s": round(time.monotonic() - t1, 1)}
    res["wall_s"] = round(time.monotonic() - t, 1)
    return res


def finding(rec, levels):
    if rec.get("head_error") and not rec.get("base_error"):
        return "CRASH"
    h, b = rec.get("head", {}), rec.get("base", {})
    vs = [h.get(f"level{lv}", {}).get("verdict") for lv in levels] + \
        [h.get("rjdiff", {}).get("verdict")]
    if "COUNTEREXAMPLE" in vs:
        return "MISCOMPILE"
    hv = [lv for lv in levels if h.get(f"level{lv}", {}).get("verdict") == "VERIFIED"]
    bv = [lv for lv in levels if b.get(f"level{lv}", {}).get("verdict") == "VERIFIED"]
    if set(bv) - set(hv):
        return "LOSS"
    if hv:
        return "VERIFIED"
    return "UNKNOWN"


# ---------------------------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--pr", type=int)
    ap.add_argument("--base")
    ap.add_argument("--head")
    ap.add_argument("--work", default=os.environ.get(
        "RJTV_PR_WORK", str(pathlib.Path.home() / ".cache/rjtv-pr")))
    ap.add_argument("--configs", default="O3-sdag,O3-gisel,O0-sdag,O0-gisel")
    ap.add_argument("--only")
    ap.add_argument("--kernels", help="a directory of extra kernel .ll files (one kernel each; "
                    "the kernel name is the name of the file's amdgpu_kernel definition)")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--prove-jobs", type=int, default=8)
    ap.add_argument("--levels", default="1,2")
    ap.add_argument("--no-prove", action="store_true")
    ap.add_argument("--no-pr-tests", action="store_true",
                    help="do not add kernels made from the functions of the changed AMDGPU tests")
    ap.add_argument("--prove-unchanged", type=int, default=0, metavar="K",
                    help="also prove the head side of the first K unchanged code objects "
                    "(sorted by kernel and configuration)")
    a = ap.parse_args()
    if (a.pr is None) == (a.base is None or a.head is None):
        ap.error("give --pr N, or --base REV and --head REV")
    levels = [int(x) for x in a.levels.split(",") if x]
    cfgs = [c for c in coverage.CONFIGS if f"{c[0]}-{c[1]}" in a.configs.split(",")]

    work = pathlib.Path(a.work).resolve()
    tag = f"pr-{a.pr}" if a.pr is not None else f"rev-{a.base[:12]}-{a.head[:12]}"
    run_dir = work / tag
    logs = run_dir / "logs"
    shutil.rmtree(run_dir / "kernels", ignore_errors=True)
    logs.mkdir(parents=True, exist_ok=True)
    clock = Clock()
    report = {"pr": a.pr, "configs": [f"{o}-{s}" for o, s, _ in cfgs], "levels": levels,
              "steps": clock.steps}
    t0 = time.monotonic()

    def write_report():
        report["total_wall_s"] = round(time.monotonic() - t0, 1)
        (run_dir / "report.json").write_text(json.dumps(report, indent=1))
        (run_dir / "report.md").write_text(render(report))

    try:
        with clock.step("tools"):
            sh(["lake", "build", "rjtv", "rjdiff"], cwd=ROOT, log=logs / "tools.log")
        with clock.step("fetch"):
            base, head, meta = resolve(a, work / "llvm-src", logs)
        report.update(base=base, head=head, meta=meta)
        with clock.step("build-base"):
            base_bin, cached = build(work / "llvm-src", work / "llvm-build", work, base, logs,
                                     "base")
        report["base_cached"] = cached
        with clock.step("build-head"):
            head_bin, cached = build(work / "llvm-src", work / "llvm-build", work, head, logs,
                                     "head")
        report["head_cached"] = cached

        ks = coverage.corpus()
        if not a.no_pr_tests:
            tk, tstats = pr_test_kernels(work / "llvm-src", base, head)
            ks += tk
            report["pr_tests"] = tstats
        if a.kernels:
            ks += [extra_kernel(p) for p in sorted(pathlib.Path(a.kernels).glob("*.ll"))]
        if a.only:
            keep = set(a.only.split(","))
            ks = [k for k in ks if k[0] in keep]
        with clock.step("compile"):
            recs = []
            with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
                futs = [ex.submit(one_kernel, run_dir / "kernels", n, t, base_bin, head_bin, cfgs)
                        for n, t in ks]
                for f in futs:
                    recs += f.result()
        with clock.step("diff"):
            changed = [r for r in recs if r.get("changed")]
        report["objects"] = len(recs)
        report["ir_errors"] = sum(1 for r in recs if "ir_error" in r)
        report["changed"] = changed
        errs = [r for r in recs if r.get("base_error") or r.get("head_error")]
        report["compile_errors"] = [{k: r.get(k) for k in ("kernel", "config", "base_error",
                                                           "head_error")} for r in errs]
        same = sorted((r for r in recs if not r.get("changed") and "ir_error" not in r
                       and not r.get("base_error")), key=lambda r: (r["kernel"], r["config"]))
        sample = same[:a.prove_unchanged]
        report["unchanged_proved"] = sample
        write_report()
        if not a.no_prove:
            with clock.step("prove"):
                jobs = [(r, s) for r in changed if "base_error" not in r or not r["base_error"]
                        for s in ("base", "head")
                        if not r.get(f"{s}_error")]
                jobs += [(r, "head") for r in sample]
                with concurrent.futures.ThreadPoolExecutor(a.prove_jobs) as ex:
                    futs = {ex.submit(prove_side, r, s, levels): (r, s) for r, s in jobs}
                    for f in concurrent.futures.as_completed(futs):
                        r, s = futs[f]
                        r[s] = f.result()
        for r in changed:
            r["finding"] = finding(r, levels) if not a.no_prove else None
    except Fail as e:
        report["error"] = str(e)
        write_report()
        print(f"[pr_check] error: {e}", file=sys.stderr)
        return 2
    with clock.step("report"):
        write_report()
    print(f"[pr_check] report: {run_dir / 'report.md'}")
    bad = [r for r in report["changed"] if r.get("finding") in ("MISCOMPILE", "CRASH")]
    return 1 if bad else 0


def render(rep):
    L = [f"# pr_check: {'PR #' + str(rep['pr']) if rep.get('pr') else 'revisions'}", ""]
    m = rep.get("meta") or {}
    if m:
        L += [f"* {m.get('title', '')} ({m.get('state', '')}) {m.get('url', '')}"]
    L += [f"* base `{rep.get('base', '?')}`, head `{rep.get('head', '?')}`",
          f"* configurations: {', '.join(rep['configs'])}; levels: {rep['levels']}",
          f"* code objects compiled on each side: {rep.get('objects', '?')}; changed: "
          f"{len(rep.get('changed', []))}; IR errors: {rep.get('ir_errors', '?')}; "
          f"compile errors: {len(rep.get('compile_errors', []))}"]
    pt = rep.get("pr_tests")
    if pt:
        fs = ", ".join(f"{k}: {v}" for k, v in sorted(pt["functions"].items()))
        L += [f"* changed AMDGPU tests: {len(pt['files'])}; their functions: {fs or 'none'}"]
    if rep.get("error"):
        L += [f"* ERROR: {rep['error']}"]
    L += [f"* total wall time: {rep.get('total_wall_s', '?')} s", "", "## Steps", "",
          "| Step | Wall time (s) | OK |", "|---|---|---|"]
    L += [f"| {s['step']} | {s['wall_s']} | {s['ok']} |" for s in rep["steps"]]
    ch = rep.get("changed", [])
    if ch:
        lv = rep["levels"]
        hdr = ["Kernel", "Config", "Words base/head", "Finding"]
        for side in ("base", "head"):
            hdr += [f"{side} L{x}" for x in lv] + [f"{side} rjdiff"]
        L += ["", "## Changed code objects", "", "| " + " | ".join(hdr) + " |",
              "|" + "---|" * len(hdr)]
        for r in sorted(ch, key=lambda r: (r["kernel"], r["config"])):
            row = [r["kernel"], r["config"],
                   f"{r.get('base_words', '-')}/{r.get('head_words', '-')}",
                   r.get("finding") or "-"]
            for side in ("base", "head"):
                s = r.get(side, {})
                if r.get(f"{side}_error"):
                    row += ["compile error"] * (len(lv) + 1)
                    continue
                row += [s.get(f"level{x}", {}).get("verdict", "-") for x in lv]
                row += [s.get("rjdiff", {}).get("verdict", "-")]
            L.append("| " + " | ".join(row) + " |")
    un = rep.get("unchanged_proved", [])
    if un:
        lv = rep["levels"]
        hdr = ["Kernel", "Config"] + [f"head L{x}" for x in lv] + ["head rjdiff", "Wall (s)"]
        L += ["", "## Unchanged code objects, head side (the same words as the base side)", "",
              "| " + " | ".join(hdr) + " |", "|" + "---|" * len(hdr)]
        for r in un:
            s = r.get("head", {})
            L.append("| " + " | ".join(
                [r["kernel"], r["config"]] + [s.get(f"level{x}", {}).get("verdict", "-")
                                               for x in lv]
                + [s.get("rjdiff", {}).get("verdict", "-"), str(s.get("wall_s", "-"))]) + " |")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    sys.exit(main())
