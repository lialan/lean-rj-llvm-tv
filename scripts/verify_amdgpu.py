#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Prove local AMDGPU result-word identities from LLVM FileCheck expectations."""

import argparse
import json
import re
import subprocess
import tempfile
import urllib.request
from collections import Counter
from pathlib import Path
from urllib.parse import quote

ROOT = "llvm/test/CodeGen/AMDGPU/"
MODEL = "a40ec2eb98d63343abb9b0f87eddc4f7e7619e4a"
REG = r"(?:s|v|ttmp)[0-9]+"
IMPORTS = """import RjArith.Int.Bitop3
import RjArith.Int.Bitfield
import RjArith.Scalar.Field
open RjArith.Int RjArith.Scalar
set_option linter.unusedSimpArgs false
"""


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def api(route):
    url = "https://api.github.com/repos/llvm/llvm-project/" + route
    with urllib.request.urlopen(url, timeout=60) as response:
        return json.load(response)


def inputs(args):
    base, head = args.base, args.head
    if args.pr:
        pr = api(f"pulls/{args.pr}")
        base, head = pr["base"]["sha"], pr["head"]["sha"]
    require(
        all(re.fullmatch("[a-f0-9]{40}", x or "") for x in (base, head)),
        "provide --pr NUMBER or --base SHA --head SHA (40 digits)",
    )
    comparison = api(f"compare/{base}...{head}")
    files = comparison["files"]
    require(len(files) < 300, "GitHub comparison may be truncated")
    base = comparison["merge_base_commit"]["sha"]
    print("Base", base, "Head", head, flush=True)
    return base, head, files


def fetch(sha, path):
    url = f"https://raw.githubusercontent.com/llvm/llvm-project/{sha}/{quote(path)}"
    with urllib.request.urlopen(url, timeout=60) as response:
        return response.read().decode()


def parse(text):
    runs, blocks = {}, {}
    for i, line in enumerate(text.splitlines(), 1):
        if not re.match(r"^\s*;\s*RUN:", line):
            continue
        cmd, sep, fc = line.partition("|")
        require(
            sep and fc.strip().startswith("FileCheck ") and "llc " in cmd,
            f"unsupported RUN line {i}",
        )
        prefixes = re.findall(r"--?check-prefix(?:es)?=([\w,-]+)", fc)
        require(prefixes or "prefix" not in fc, "unsupported FileCheck prefixes")
        runs[i] = (cmd, set(",".join(prefixes or ["CHECK"]).split(",")))
    for match in re.finditer(r"^define [^\n]*?@([\w.$-]+)\(.*?^}", text, re.M | re.S):
        # Some hand-written checks immediately precede the definition.
        start = text.rfind("\n\n", 0, match.start())
        pre = text[start + 2 if start >= 0 else 0 : match.start()]
        block = (pre if "-LABEL:" in pre else "") + match[0]
        for label in re.findall(r"^\s*;\s*[\w-]+-LABEL:[ \t]*(.*)$", block, re.M):
            require(
                label.strip().removeprefix("{{^}}").removesuffix("{{.*$}}")
                in (match[1] + ":", "@" + match[1]),
                "unmatched function label for " + match[1],
            )
        blocks[match[1]] = block
    require(runs and blocks, "no usable RUN lines or functions")
    require(
        len(blocks) == len(re.findall(r"^\s*define\s", text, re.M)), "unparsed function"
    )
    require(
        text.count("-LABEL:") == sum(b.count("-LABEL:") for b in blocks.values()),
        "unmatched FileCheck label",
    )
    for prefix in sorted(set().union(*(ps for _, ps in runs.values()))):
        # Ignore dummy checks generated solely to consume unused prefixes.
        dummy = re.escape("{{.*}}")
        pattern = rf"^\s*;\s*{re.escape(prefix)}(?:-[A-Z0-9-]+)?:(?![ \t]*{dummy}\s*$)"
        count = len(re.findall(pattern, text, re.M))
        require(
            count == sum(len(re.findall(pattern, b, re.M)) for b in blocks.values()),
            "checks outside recognized functions",
        )
        require(
            not re.search(
                rf"^\s*;\s*{re.escape(prefix)}-(?:DAG|SAME|EMPTY|COUNT-\d+):",
                text,
                re.M,
            ),
            "unsupported FileCheck directive",
        )
    return runs, blocks


def checks(block, prefixes):
    result = []
    for line in block.splitlines():
        m = re.fullmatch(r"\s*;\s*([\w-]+):\s*(.*)", line)
        if not m:
            continue
        key, value = m.groups()
        if key.endswith("-LABEL") or key.endswith("-NOT"):
            continue
        if key.removesuffix("-NEXT") not in prefixes:
            continue
        value = value.split(";")[0].strip()
        if value and not value.startswith("s_delay_alu "):
            result.append(value)
    return result


def value(token):
    if re.fullmatch(REG, token):
        return token
    require(
        re.fullmatch(r"-?(?:0x[\da-fA-F]+|[0-9]+)", token),
        "unsupported operand " + token,
    )
    n = int(token, 0)
    require(-(1 << 31) <= n < 1 << 32, "immediate outside i32")
    return hex(n % (1 << 32))


def expression(lines):
    # Reject disconnected edits even if the last output happens to agree.
    needed = {lines[-1].partition(" ")[2].split(",")[0]}
    for line in reversed(lines):
        operands = line.partition(" ")[2].partition(" bitop3:")[0]
        dst, *src = operands.split(", ")
        require(dst in needed, "multiple independent results")
        needed.discard(dst)
        needed.update(src)
    regs = {}
    for line in lines:
        op, _, rest = line.partition(" ")
        args, sep, table = rest.partition(" bitop3:")
        dst, *src = args.split(", ")
        require(
            re.fullmatch(r"[sv][0-9]+", dst) and op.startswith(dst[0] + "_"),
            "unsupported destination in " + line,
        )
        xs = [regs.get(s, value(s)) for s in src]
        require(bool(sep) == (op == "v_bitop3_b32"), "invalid BITOP3 operand")
        binary = re.fullmatch(r"(?:v_(and|or|xor)_b32_e32|s_(and|or|xor)_b32)", op)
        if binary:
            a, b = xs
            token = {"and": "&&&", "or": "|||", "xor": "^^^"}[binary[1] or binary[2]]
            expr = f"{a} {token} {b}"
        elif op in ("v_mov_b32_e32", "s_mov_b32", "v_not_b32_e32"):
            (a,) = xs
            expr = "~~~" + a if "not" in op else a
        elif op in ("s_bfe_i32", "s_bfe_u32"):
            a, b = xs
            expr = f"({'bfeI' if op == 's_bfe_i32' else 'bfeU'} {a} {b}).1"
        elif op in (
            "v_bfe_i32",
            "v_bfe_u32",
            "v_bfi_b32",
            "v_bitop3_b32",
            "v_and_or_b32",
            "v_or3_b32",
            "v_xor3_b32",
        ):
            a, b, c = xs
            if op == "v_bitop3_b32":
                t = int(table, 0)
                require(0 <= t < 256, "invalid truth table")
                expr = f"truthTable {a} {b} {c} {hex(t)}"
            elif op == "v_and_or_b32":
                expr = f"({a} &&& {b}) ||| {c}"
            elif op in ("v_or3_b32", "v_xor3_b32"):
                expr = (" ||| " if op == "v_or3_b32" else " ^^^ ").join(xs)
            else:
                field = {
                    "v_bfe_i32": "extractSigned",
                    "v_bfe_u32": "extractUnsigned",
                    "v_bfi_b32": "insert",
                }[op]
                expr = f"bitfieldLane .{field} {a} {b} {c}"
        else:
            raise ValueError("unsupported opcode " + op)
        require(len(expr) < 4096, "expression too large")
        regs[dst] = f"({expr})"
    return dst, regs[dst]


def merge_word(a, b):
    # Handle a loop-invariant NOT folded into a CAS update inside the loop.
    original = a
    note = ""

    def load_dst(lines):
        (reg,) = [
            s.split()[1].rstrip(",") for s in lines if s.startswith("ds_load_b32 ")
        ]
        require(re.fullmatch(r"v\d+", reg), "unsupported load destination")
        return reg

    left, right = load_dst(a), load_dst(b)
    if left != right:
        swap = {left: right, right: left}
        a = [re.sub(r"\bv\d+\b", lambda m: swap.get(m[0], m[0]), s) for s in a]
        note = f" (base {left}/{right} swapped)"
    (merge,) = [s for s in b if s.startswith("v_bitop3_b32 ")]
    match = re.fullmatch(
        r"v_bitop3_b32 (v\d+), (v\d+), (v\d+), (v\d+) bitop3:(\w+)", merge
    )
    require(match, "unsupported merge")
    d, x, y, mask, _ = match.groups()
    neg = f"v_not_b32_e32 {mask}, {mask}"
    old = f"v_and_or_b32 {d}, {x}, {mask}, {y}"
    require(
        d == y
        and len({x, y, mask}) == 3
        and a.count(neg) == a.count(old) == 1
        and [s for s in a[a.index(neg) + 1 :] if re.search(rf"\b{mask}\b", s)] == [old]
        and [merge if s == old else s for s in a if s != neg] == b
        and any(
            re.fullmatch(rf"ds_cmpstore_rtn_b32 {d}, v\d+, {d}, {x}", s)
            for s in b[b.index(merge) + 1 :]
        ),
        "unmatched CAS update",
    )
    before = [original[a.index(neg)], "...", original[a.index(old)]]

    # Rename the three independent inputs consistently to share the lemma.
    def normalize(lines):
        return re.sub(
            REG, lambda m: {x: "v0", y: "v1", mask: "v2"}[m[0]], expression(lines)[1]
        )

    return before, [merge], d + note, (32, normalize([neg, old]), normalize([merge]))


def changed(a, b):
    if any(s.startswith("ds_cmpstore_") for s in b) and any(
        s.startswith("v_bitop3_b32 ") for s in b
    ):
        return merge_word(a, b)
    while a and b and a[0] == b[0]:
        a, b = a[1:], b[1:]
    suffix = []
    while a and b and a[-1] == b[-1]:
        suffix.append(a.pop())
        b.pop()
    require(a and b, "one-sided change")
    # Follow a shared combining instruction to the first comparable word.
    if suffix and suffix[-1].startswith(("v_or3_b32 ", "s_bfe_i32 ", "s_bfe_u32 ")):
        op, operands = suffix[-1].split(" ", 1)
        dst, *src = operands.split(", ")
        if (
            (op == "v_or3_b32" or a[-1].startswith("s_or_b32 "))
            and dst in src
            and all(line[-1].partition(" ")[2].split(",")[0] == dst for line in (a, b))
        ):
            a.append(suffix[-1])
            b.append(suffix.pop())
    out, lhs = expression(a)
    other, rhs = expression(b)
    require(out == other, "destination mismatch")
    scratch = {s.split()[1].rstrip(",") for s in a + b} - {out}
    require(
        not scratch or not re.search(r"[sv]\[\d+:\d+\]", " ".join(suffix)),
        "possible scratch register range use",
    )
    require(
        not scratch.intersection(re.findall(REG, " ".join(suffix))),
        "additional register use after slice",
    )
    return a, b, out, (32, lhs, rhs)


def added(body, b):
    body = "\n".join(line.partition(";")[0] for line in body.splitlines())
    calls = re.findall(
        r"call i32 @llvm\.amdgcn\.([us])bfe\.i32\(i32 %[\w.]+, i32 (-?\d+), i32 (-?\d+)\)",
        body,
    )
    if calls:
        ((sign, off, width),) = calls
        (op,) = [s for s in b if re.match(r"[sv]_bfe_[iu]32 ", s)]
        dst, rhs = expression([op])
        src = op.split(", ")[1]
        require(re.fullmatch(REG, src), "expected input register")
        ref = f"v_bfe_{'i' if sign == 's' else 'u'}32 v0, {src}, {off}, {width}"
        ir = [s.strip() for s in body.splitlines() if "call i32 @llvm.amdgcn." in s]
        require(len(ir) == 1, "ambiguous intrinsic")
        return ir, [op], dst, (32, expression([ref])[1], rhs)
    ir = [s.strip() for s in body.splitlines() if " = xor i16 " in s]
    require(len(ir) == 2, "unsupported added test")
    xor = r"(%[\w.]+) = xor i16 (%[\w.]+), (%[\w.]+)"
    first, second = [re.fullmatch(xor, s) for s in ir]
    require(
        first
        and second
        and first[1] == second[2]
        and len({first[2], first[3], second[3]}) == 3,
        "expected XOR of three distinct inputs",
    )
    (op,) = [s for s in b if s.startswith("v_bitop3_b16 ")]
    match = re.fullmatch(r"v_bitop3_b16 (v\d+(?:\.[lh])?), (.+) bitop3:(\w+)", op)
    require(match, "unsupported B16 layout")
    dst, sources, table = match.groups()
    regs = [
        s.split()[1].rstrip(",") for s in b[: b.index(op)] if s.startswith("v_add_f16_")
    ]
    inputs = sources.split(", ")
    require(
        len(regs) == 3
        and len(set(regs)) == 3
        and sorted(inputs) == sorted(regs)
        and all(re.fullmatch(r"v\d+(?:\.[lh])?", r) for r in regs),
        "cannot pair three half-word inputs",
    )
    t = int(table, 0)
    require(0 <= t < 256, "invalid truth table")
    args = " ".join(f"(v{regs.index(r)}.setWidth 32)" for r in inputs)
    return (
        ir,
        [op],
        dst,
        (16, "v0 ^^^ v1 ^^^ v2", f"(truthTable {args} {hex(t)}).setWidth 16"),
    )


def theorem(name, pair):
    width, lhs, rhs = pair
    vs = sorted(set(re.findall(rf"\b{REG}\b", lhs + " " + rhs)))
    binder = f"({' '.join(vs)} : BitVec {width})" if vs else ""
    proof = """  try simp only [bitfieldLane, bfeI, bfeU, withScc, RjArith.Scalar.extract,
    truthTable, truthTableWords, tableWords, Vector.getElem_ofFn]
  all_goals try simp [BitVec.and_or_distrib_right, BitVec.ushiftRight_or_distrib]
  all_goals first | ac_rfl | bv_decide"""
    if "truthTable " in lhs + rhs and 0 < len(vs) <= 4:
        fallback = proof.strip().replace("\n", "\n  ")
        # Generalize data constants only. The BITOP3 table is an 8-bit operand.
        constants = sorted(
            set(re.findall(r"0x[0-9a-f]+", lhs + rhs)) - {"0x0", "0xffffffff"}
        )
        generalize = ""
        if width == 32:
            for c in constants:
                if re.search(rf"{c}(?![0-9a-f)])", lhs + " " + rhs) and len(vs) < 4:
                    k = f"k{len(vs)}"
                    generalize += f"generalize ({c} : BitVec 32) = {k}\n    "
                    vs.append(k)
        cases = " <;> ".join(f"cases {v}[i]" for v in vs)
        proof = f"""  first
  | {generalize}ext i hi
    have mask : ({2**width-1}#{width})[i] = true := BitVec.getElem_allOnes i hi
    simp [bitfieldLane, truthTable, truthTableWords, tableWords, mask]
    all_goals {cases} <;> decide
  | {fallback}"""
    return f"\ntheorem {name} {binder} :\n    ({lhs} : BitVec {width}) =\n    {rhs} := by\n{proof}\n#print axioms {name}\n"


def verify(out, proofs):
    source = out / "Check.lean"
    source.write_text(IMPORTS + "".join(theorem(n, p) for p, n in proofs.items()))
    if not proofs:
        return {}
    model = prepare_model(out)
    # Isolate failures so one unproved goal cannot hide the others.
    passed = check(model, source, out / "proofs.log")
    if passed is None:
        print("Lean errors, see", out / "proofs.log")
        passed = {}
        for pair, name in proofs.items():
            single = out / f"{name}.lean"
            single.write_text(IMPORTS + theorem(name, pair))
            passed.update(check(model, single, out / f"{name}.log") or {})
    return passed


def prepare_model(out):
    modules = re.findall(r"^import (.+)$", IMPORTS, re.M)
    model = out / "model"
    subprocess.run(["git", "init", "-q", model], check=True)
    subprocess.run(
        [
            "git",
            "fetch",
            "-q",
            "--depth=1",
            "https://github.com/lialan/lean-rj-arith.git",
            MODEL,
        ],
        cwd=model,
        check=True,
    )
    subprocess.run(["git", "checkout", "-q", "--detach", MODEL], cwd=model, check=True)
    subprocess.run(["lake", "build", *modules], cwd=model, check=True)
    return model


def check(model, source, log_path):
    with log_path.open("w") as log:
        run = subprocess.run(
            ["lake", "env", "lean", source],
            cwd=model,
            stdout=log,
            stderr=subprocess.STDOUT,
        )
    if run.returncode:
        return None
    text = log_path.read_text()
    passed = {}
    for name, deps in re.findall(r"'(case\d+)' depends on axioms: \[([^\]]*)\]", text):
        extra = set(re.split(r",\s*", deps)) - {
            "propext",
            "Classical.choice",
            "Quot.sound",
        }
        if not extra:
            passed[name] = "PROVED"
        elif all(
            re.fullmatch(rf"{name}\._native\.bv_decide\.ax_[0-9_]+", d) for d in extra
        ):
            passed[name] = "NATIVE"
    for name in re.findall(r"'(case\d+)' does not depend on any axioms", text):
        passed[name] = "PROVED"
    return passed


def cases(before, after):
    runs, blocks = parse(after)
    prev, old = parse(before) if before else (runs, {})
    require(
        [v[0] for v in prev.values()] == [v[0] for v in runs.values()],
        "RUN configurations changed",
    )
    for fn in sorted(old.keys() - blocks.keys()):
        yield fn, 0, "removed", None, "removed test"
    for fn, body in blocks.items():
        if old.get(fn) == body and runs == prev:
            continue
        kind = "changed" if fn in old else "added"
        if fn not in old and not any(checks(body, p) for _, p in runs.values()):
            yield fn, 0, kind, None, "no assembly checks"
        for (line, (_, new)), (_, base) in zip(runs.items(), prev.values()):
            a, b = checks(old.get(fn, ""), base), checks(body, new)
            if a == b:
                continue
            try:
                result = changed(a, b) if fn in old else added(body, b)
            except ValueError as e:
                yield fn, line, kind, None, str(e)
            else:
                yield fn, line, kind, result, ""


def result_summary(totals):
    output = "\n".join(
        f"{kind} {status} {n}" for (kind, status), n in sorted(totals.items())
    )
    complete = bool(totals) and all(status == "PROVED" for _, status in totals)
    return output, 0 if complete else 1


def render_comment(template, base, head, totals, revision):
    lines = []
    for kind, description in [
        ("changed", "changed sequences"),
        ("added", "added cases"),
    ]:
        count = sum(n for (k, _), n in totals.items() if k == kind)
        if count:
            lines.append(f"**{totals[kind,'PROVED']}/{count} {description}**")
    summary = " and ".join(lines)
    gaps = []
    for (kind, status), n in sorted(totals.items()):
        if status == "NATIVE":
            gaps.append(
                f"{n} {kind} case{'s' if n != 1 else ''} using native evaluation"
            )
        elif status == "UNKNOWN":
            label = {
                "file": "unsupported file" + ("s" if n != 1 else ""),
                "removed": "removed tests",
            }.get(kind, kind + " cases")
            gaps.append(f"{n} {label}" if kind == "file" else f"{n} unchecked {label}")
    excluded = "\nCoverage gaps include " + " and ".join(gaps) + "." if gaps else ""
    scope = ""
    if any(k == "changed" for k, _ in totals):
        scope = "Changed cases compare the old and new result words for arbitrary matching inputs."
    if any(k == "added" for k, _ in totals):
        scope += (
            "\nAdded cases compare a local IR operation with its expected instruction."
        )
    output, exit_status = result_summary(totals)
    return template.read_text().format(
        output=output,
        exit_status=exit_status,
        summary=summary,
        model=MODEL,
        base=base,
        head=head,
        gaps=excluded,
        scope=scope.strip(),
        revision=revision,
    )


def comment(out, base, head, totals):
    if __file__ == "<stdin>" or not any(status == "PROVED" for _, status in totals):
        return
    script = Path(__file__).resolve()
    root = script.parents[1]
    template = root / "docs/PR-comment-template.md"
    if not template.is_file() or not (root / ".git").exists():
        print("Run from a lean-rj-llvm-tv checkout to generate a PR comment.")
        return
    # Pin the exact script that produced these results, even as main advances.
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=root, text=True
    ).strip()
    committed = subprocess.run(
        ["git", "show", f"{revision}:scripts/verify_amdgpu.py"],
        cwd=root,
        capture_output=True,
    )
    if committed.returncode or committed.stdout != script.read_bytes():
        print("Skipping PR comment because the verifier differs from HEAD.")
        return
    draft = render_comment(template, base, head, totals, revision)
    (out / "PR-comment.md").write_text(draft)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pr", type=int, help="llvm-project PR number")
    parser.add_argument("--base", help="full base commit hash")
    parser.add_argument("--head", help="full head commit hash")
    args = parser.parse_args()
    if bool(args.pr) == bool(args.base or args.head) or bool(args.base) != bool(
        args.head
    ):
        parser.error("use --pr NUMBER or --base SHA --head SHA")
    base, head, files = inputs(args)
    out = Path(tempfile.mkdtemp(prefix="amdgpu-check-"))
    print("Results", out, flush=True)
    (out / "revisions.txt").write_text(f"base {base}\nhead {head}\nmodel {MODEL}\n")
    rows, proofs, slices = [], {}, []
    for item in files:
        path = item["filename"]
        if not path.startswith(ROOT):
            if item.get("previous_filename", "").startswith(ROOT):
                rows.append(
                    (
                        "file",
                        item["previous_filename"],
                        "-",
                        0,
                        "",
                        "renamed out of scope",
                    )
                )
            continue
        label = path[len(ROOT) :]
        try:
            require(
                path.endswith(".ll") and item["status"] in ("added", "modified"),
                "unsupported file or change type",
            )
            before = fetch(base, path) if item["status"] == "modified" else ""
            after = fetch(head, path)
            for fn, line, kind, result, reason in cases(before, after):
                if result:
                    a, b, dst, pair = result
                    lemma = proofs.setdefault(pair, f"case{len(proofs)+1}")
                    slices.append(f"@@ {label}:{line} @{fn} {kind} -> {dst} {lemma} @@")
                    slices.extend("- " + s for s in a)
                    slices.extend("+ " + s for s in b)
                    slices.append("")
                else:
                    lemma = ""
                rows.append((kind, label, fn, line, lemma, reason))
        except ValueError as e:
            rows.append(("file", label, "-", 0, "", str(e)))
    (out / "slices.diff").write_text("\n".join(slices))
    passed = verify(out, proofs)
    totals = Counter()
    with (out / "results.tsv").open("w") as log:
        print(
            "status",
            "kind",
            "file",
            "function",
            "run",
            "theorem",
            "reason",
            sep="\t",
            file=log,
        )
        for kind, label, fn, line, lemma, reason in rows:
            status = passed.get(lemma, "UNKNOWN")
            if status == "NATIVE":
                reason = "bv_decide uses native evaluation"
            if lemma and lemma not in passed:
                reason = "Lean did not prove equality, see proofs.log"
            totals[kind, status] += 1
            print(status, kind, label, fn, line, lemma, reason, sep="\t", file=log)
    output, exit_status = result_summary(totals)
    print(output or "No comparable AMDGPU test sequences")
    comment(out, base, head, totals)
    return exit_status


if __name__ == "__main__":
    raise SystemExit(main())
