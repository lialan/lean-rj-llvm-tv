#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Print the body words of an elementwise kernel as a Lean array.

Reads `kernel.dis` (llvm-objdump disassembly with the encoding in the trailing comment) of one
fixture. The kernel text is: the prologue (the first PROLOGUE_WORDS words, the same in every
fixture), the body, and `s_endpgm`. The script prints the words of the body, four per line, in the
form `#[0x...#32, ...]`. Deterministic: the output depends only on the input file.

Usage: gen_body.py fixtures/<name>/kernel.dis
"""
import re
import sys

PROLOGUE = [0xB9800641, 0x00000001, 0xBEC00180, 0x7E000000,
            0xEE174040, 0x00040000, 0x00000000]
ENDPGM = 0xBFB00000

# A branch has its target after the encoding (`<kernel+0x60>`).
LINE = re.compile(r"^\s+(\S+).*//\s*[0-9A-Fa-f]+:\s*((?:[0-9A-Fa-f]{8}\s*)+)(?:<[^>]*>)?\s*$")


def kernel_words(path):
    words = []
    started = False
    with open(path) as f:
        for line in f:
            if re.match(r"^[0-9A-Fa-f]+ <.*>:", line):
                if started:
                    break
                started = True
                continue
            if not started:
                continue
            m = LINE.match(line)
            if not m:
                continue
            mnem = m.group(1)
            ws = [int(w, 16) for w in m.group(2).split()]
            words.extend(ws)
            if mnem == "s_endpgm":
                return words
    raise SystemExit(f"{path}: no s_endpgm in the first kernel")


def body_words(path):
    ws = kernel_words(path)
    if ws[:len(PROLOGUE)] != PROLOGUE:
        raise SystemExit(f"{path}: the prologue differs from the expected one")
    if ws[-1] != ENDPGM:
        raise SystemExit(f"{path}: the kernel does not end with s_endpgm")
    return ws[len(PROLOGUE):-1]


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    ws = body_words(sys.argv[1])
    items = [f"0x{w:08X}#32" for w in ws]
    lines = [", ".join(items[i:i + 4]) for i in range(0, len(items), 4)]
    print("#[" + ",\n  ".join(lines) + "]")


if __name__ == "__main__":
    main()
