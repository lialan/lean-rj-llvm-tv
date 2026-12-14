#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write the IR texts that Lean modules embed from the fixture files, byte for byte.

Usage: sync_src_texts.py [--check]

Each row of TABLE names a Lean file, a `def NAME : String := "..."` in it, and the fixture file
whose text the literal must be. Without --check the script rewrites the literals; with --check it
changes nothing and exits 1 if a literal differs from its file. A certificate binds a literal to
the user's file by `rfl` (`Cert.lean`), so the literals must come from the files, never from a
hand edit.
"""
import sys

TABLE = [
    ("RjLLVM/LLVM/Fill.lean", "fillSrc", "fixtures/fill_i32/input.ll"),
    ("RjLLVM/LLVM/Add3Kernel.lean", "add3Src", "fixtures/add3_i32/input.ll"),
    ("RjLLVM/Gen/Source/Examples.lean", "fill_i32_src", "fixtures/fill_i32/input.ll"),
    ("RjLLVM/Gen/Source/Examples.lean", "add3_i32_src", "fixtures/add3_i32/input.ll"),
    ("RjLLVM/Gen/Source/Examples.lean", "xorsub_i32_src", "fixtures/xorsub_i32/input.ll"),
    ("RjLLVM/Gen/Source/Examples.lean", "shlor_i32_src", "fixtures/shlor_i32/input.ll"),
    ("RjLLVM/Gen/Source/Examples.lean", "madd_i32_src", "fixtures/madd_i32/input.ll"),
    ("RjLLVM/Gen/CFG/ExamplesU.lean", "uniform_i32_src", "fixtures/uniform_i32/input.ll"),
    ("RjLLVM/Gen/CFG/ExamplesU.lean", "sum4_i32_src", "fixtures/sum4_i32/input.ll"),
    ("RjLLVMTest/CFGLoops.lean", "sum_n_i32_src", "fixtures/sum_n_i32/input.ll"),
    ("RjLLVMTest/CFGLoops.lean", "prod_n_i32_src", "fixtures/prod_n_i32/input.ll"),
]


def quote(text):
    out = []
    for c in text:
        if c == "\\":
            out.append("\\\\")
        elif c == '"':
            out.append('\\"')
        elif c == "\t":
            out.append("\\t")
        elif c == "\n" or 0x20 <= ord(c):
            out.append(c)
        else:
            out.append("\\x%02x" % ord(c))
    return '"' + "".join(out) + '"'


def literal_span(src, name):
    head = f"def {name} : String := "
    start = src.index(head) + len(head)
    if src[start] != '"':
        raise SystemExit(f"{name}: the definition is not a string literal")
    i = start + 1
    while src[i] != '"':
        i += 2 if src[i] == "\\" else 1
    return start, i + 1


def main():
    check = "--check" in sys.argv[1:]
    bad = 0
    for lean, name, fixture in TABLE:
        src = open(lean, encoding="utf-8").read()
        a, b = literal_span(src, name)
        want = quote(open(fixture, encoding="utf-8").read())
        if src[a:b] == want:
            continue
        bad += 1
        if check:
            print(f"sync_src_texts: {lean} {name} differs from {fixture}")
        else:
            open(lean, "w", encoding="utf-8").write(src[:a] + want + src[b:])
            print(f"sync_src_texts: {lean} {name} <- {fixture}")
    if check and bad:
        sys.exit(1)


if __name__ == "__main__":
    main()
