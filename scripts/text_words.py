#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Print the kernel text of a code object as a Lean array (docs/timing.md).

usage: text_words.py <kernel.dis> <hsaco> [--lean]

The text is the words from the kernel's entry (the first `<name>:` line of kernel.dis) to the end
of the first `s_endpgm` of kernel.dis, read from <hsaco> (the fixture's code object or a mutant of
it: scripts/mutate.py keeps every instruction's address). The script prints the entry address and
the words, one line: `0x1600 0xB9800641 ...`; with --lean, a Lean `#[...]` literal.
"""
import os
import re
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mutate import pt_loads, file_offset, dis_lines, die  # noqa: E402

ENTRY = re.compile(r"^([0-9A-Fa-f]+) <([^>]+)>:")


def text_range(dis_path):
    entry = None
    with open(dis_path) as f:
        for line in f:
            m = ENTRY.match(line)
            if m:
                entry = int(m.group(1), 16)
                break
    if entry is None:
        die(f"{dis_path}: no entry line")
    end = None
    for addr, (text, enc) in sorted(dis_lines(dis_path).items()):
        if addr >= entry and text.startswith("s_endpgm"):
            end = addr + len(enc)
            break
    if end is None:
        die(f"{dis_path}: no s_endpgm")
    return entry, end


def main(argv):
    lean = "--lean" in argv
    args = [a for a in argv if a != "--lean"]
    if len(args) != 2:
        die("usage: text_words.py <kernel.dis> <hsaco> [--lean]")
    entry, end = text_range(args[0])
    data = open(args[1], "rb").read()
    off = file_offset(pt_loads(data), entry, end - entry)
    words = struct.unpack_from(f"<{(end - entry) // 4}I", data, off)
    if lean:
        print("#[" + ", ".join(f"0x{w:08X}#32" for w in words) + "]")
    else:
        print(f"{entry:#x} " + " ".join(f"0x{w:08X}" for w in words))


if __name__ == "__main__":
    main(sys.argv[1:])
