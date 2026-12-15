#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Make mutated copies of a fixture's kernel.hsaco (docs/regression.md).

usage: mutate.py <fixture dir> <out dir> [--check] [name ...]

For each mutant of the fixture (all, or the given names), the script writes <out dir>/<name>.hsaco:
a copy of <fixture dir>/kernel.hsaco with the bytes of one or more instructions replaced.

The script checks, for each patch:
  * kernel.dis has an instruction at the address, with the expected mnemonic text and encoding;
  * one PT_LOAD program header of the ELF file contains the address; the file offset is
    address - p_vaddr + p_offset, inside p_filesz;
  * the file bytes at that offset are the encoding that kernel.dis shows (little-endian words);
  * the new bytes have the same length as the old ones.
With --check, it also disassembles each mutant with llvm-objdump (--mcpu=gfx1250) and checks the
text at the address. LLVM_OBJDUMP selects the tool (default $HOME/llvm-project/build/bin/llvm-objdump).

The new encodings were made with llvm-mc -triple=amdgcn-amd-amdhsa -mcpu=gfx1250 -show-encoding.
"""
import os
import re
import struct
import subprocess
import sys

NOP = bytes([0x00, 0x00, 0x80, 0xBF])  # s_nop 0
WAIT_LOADCNT0 = bytes([0x00, 0x00, 0xC0, 0xBF])  # s_wait_loadcnt 0x0
WAIT_KMCNT0 = bytes([0x00, 0x00, 0xC7, 0xBF])  # s_wait_kmcnt 0x0
ADD3 = bytes([0x01, 0x00, 0x55, 0xD6, 0x02, 0x03, 0x0E, 0x04])  # v_add3_u32 v1, v2, v1, v3
# global_store_b32 v0, v1, s[4:5] scale_offset
STORE_V1 = bytes([0x04, 0x80, 0x06, 0xEE, 0x00, 0x00, 0x81, 0x00, 0x00, 0x00, 0x00, 0x00])

# fixture -> name -> list of (address, old text prefix, new bytes, expected objdump text prefix)
MUTANTS = {
    "fill_i32": {
        # global_store_b32 v0, v1, s[0:1] offset:4 scale_offset
        "store_off4": [(0x152C, "global_store_b32 v0, v1, s[0:1] scale_offset",
                        bytes([0x00, 0x80, 0x06, 0xEE, 0x00, 0x00, 0x81, 0x00,
                               0x00, 0x04, 0x00, 0x00]),
                        "global_store_b32 v0, v1, s[0:1] offset:4 scale_offset")],
        # s_bitset0_b32 exec_lo, 31 in place of v_nop: lane 31 does not store
        "last_lane": [(0x150C, "v_nop", bytes([0x9F, 0x10, 0xFE, 0xBE]),
                       "s_bitset0_b32 exec_lo, 31")],
        # s_load_b96 s[0:2], s[0:1], 0x4 nv: the kernarg read at offset 4
        "kernarg_off": [(0x151C, "s_load_b96 s[0:2], s[0:1], 0x0 nv",
                         bytes([0x00, 0xA0, 0x10, 0xF4, 0x04, 0x00, 0x00, 0xF8]),
                         "s_load_b96 s[0:2], s[0:1], 0x4 nv")],
        # s_nop 0 in place of s_endpgm: the wave runs on into s_code_end
        "no_endpgm": [(0x1538, "s_endpgm", NOP, "s_nop 0")],
        # s_branch -1 in place of s_endpgm: the wave loops at that address until the fuel ends
        "no_endpgm_loop": [(0x1538, "s_endpgm", bytes([0xFF, 0xFF, 0xA0, 0xBF]), "s_branch")],
        # three s_nop 0 in place of the 12-byte store
        "no_store": [(0x152C, "global_store_b32 v0, v1, s[0:1] scale_offset", NOP * 3, "s_nop 0")],
        # a word that the gfx1250 decoder rejects, in place of v_nop
        "bad_opcode": [(0x150C, "v_nop", bytes([0x00, 0x00, 0xFF, 0xBF]), ".long 0xbfff0000")],
    },
    "add3_i32": {
        # v_add3_u32 v1, v2, v2, v3: b + b + c in place of b + a + c
        "swap_src": [(0x1654, "v_add3_u32 v1, v2, v1, v3",
                      bytes([0x01, 0x00, 0x55, 0xD6, 0x02, 0x05, 0x0E, 0x04]),
                      "v_add3_u32 v1, v2, v2, v3")],
        # v_add3_u32 v1, v1, v2, v3: the same sum, the first two operands swapped
        "swap_ok": [(0x1654, "v_add3_u32 v1, v2, v1, v3",
                     bytes([0x01, 0x00, 0x55, 0xD6, 0x01, 0x05, 0x0E, 0x04]),
                     "v_add3_u32 v1, v1, v2, v3")],
        # The wait mutants of plan section 4 C4 (scripts/test_timing.sh, docs/timing.md).
        # s_nop 0 in place of s_wait_kmcnt 0: the loads read s[6:11] before the s_load completes
        "t_no_kmwait": [(0x1624, "s_wait_kmcnt 0x0", NOP, "s_nop 0")],
        # s_wait_loadcnt 0 in place of s_wait_kmcnt 0: the wrong counter
        "t_kmwait_load": [(0x1624, "s_wait_kmcnt 0x0", WAIT_LOADCNT0, "s_wait_loadcnt 0x0")],
        # s_wait_kmcnt 1 in place of s_wait_kmcnt 0
        "t_kmwait1": [(0x1624, "s_wait_kmcnt 0x0", bytes([0x01, 0x00, 0xC7, 0xBF]),
                       "s_wait_kmcnt 0x1")],
        # the s_wait_loadcnt 0 moved after the v_add3_u32: v_add3_u32 at 0x1650, the wait at 0x1658
        "t_late_loadwait": [(0x1650, "s_wait_loadcnt 0x0", ADD3[0:4], "v_add3_u32 v1, v2, v1, v3"),
                            (0x1654, "v_add3_u32 v1, v2, v1, v3", ADD3[4:8] + WAIT_LOADCNT0,
                             None)],
        # s_wait_loadcnt 1 in place of s_wait_loadcnt 0
        "t_loadwait1": [(0x1650, "s_wait_loadcnt 0x0", bytes([0x01, 0x00, 0xC0, 0xBF]),
                         "s_wait_loadcnt 0x1")],
        # s_wait_kmcnt 0 in place of s_wait_loadcnt 0: the wrong counter
        "t_loadwait_km": [(0x1650, "s_wait_loadcnt 0x0", WAIT_KMCNT0, "s_wait_kmcnt 0x0")],
        # s_wait_dscnt 0 in place of s_wait_loadcnt 0: a wait the timing table does not cover
        "t_unknown_wait": [(0x1650, "s_wait_loadcnt 0x0", bytes([0x00, 0x00, 0xC6, 0xBF]),
                            "s_wait_dscnt 0x0")],
        # the store before the v_add3_u32: v_add3_u32 overwrites v1 while the store may not have
        # read it (store at 0x1654, v_add3_u32 at 0x1660)
        "t_store_src": [(0x1654, "v_add3_u32 v1, v2, v1, v3", STORE_V1[0:8],
                         "global_store_b32 v0, v1, s[4:5] scale_offset"),
                        (0x165C, "global_store_b32 v0, v1, s[4:5] scale_offset",
                         STORE_V1[8:12] + ADD3, None)],
        # global_store_b32 v0, v0, s[4:5] in place of the third load: a store while two loads
        # are outstanding
        "t_mem_conflict": [(0x1644, "global_load_b32 v3, v0, s[10:11] scale_offset",
                            bytes([0x04, 0x80, 0x06, 0xEE, 0x00, 0x00, 0x01, 0x00,
                                   0x00, 0x00, 0x00, 0x00]),
                            "global_store_b32 v0, v0, s[4:5] scale_offset")],
        # positive controls: an independent v_mov_b32 in place of s_clause, the waits kept
        "t_indep_alu": [(0x1628, "s_clause 0x2", bytes([0x80, 0x02, 0x08, 0x7E]),
                         "v_mov_b32_e32 v4, 0")],
        "t_indep_alu_v0": [(0x1628, "s_clause 0x2", bytes([0x00, 0x03, 0x08, 0x7E]),
                            "v_mov_b32_e32 v4, v0")],
    },
    "lshrc_i32": {
        # v_ashrrev_i32 in place of v_lshrrev_b32: an arithmetic shift for the IR's `lshr`
        "ashr_for_lshr": [(0x1638, "v_lshrrev_b32_e32 v1, 5, v1",
                           bytes([0x85, 0x02, 0x02, 0x34]), "v_ashrrev_i32_e32 v1, 5, v1")],
    },
    "pf_add_i32": {
        # Wait mutants next to the body prefetch global_prefetch_b8 v1, s[6:7] offset:256.
        # s_nop 0 in place of s_wait_loadcnt 0: v_add and the store read the loads' results early
        "t_pf_no_loadwait": [(0x1660, "s_wait_loadcnt 0x0", NOP, "s_nop 0")],
        # s_wait_loadcnt 0 moved after v_add_nc_u32 (the store keeps the wait before it)
        "t_pf_late_loadwait": [(0x1660, "s_wait_loadcnt 0x0", bytes([0x03, 0x05, 0x04, 0x4A]),
                                "v_add_nc_u32_e32 v2, v3, v2"),
                               (0x1664, "v_add_nc_u32_e32 v2, v3, v2", WAIT_LOADCNT0,
                                "s_wait_loadcnt 0x0")],
        # s_nop 0 in place of s_wait_kmcnt 0: the prefetch and the loads read s[2:7] early
        "t_pf_no_kmwait": [(0x1634, "s_wait_kmcnt 0x0", NOP, "s_nop 0")],
        # positive control: s_wait_kmcnt 0 moved after the prefetch (in place of s_clause): only
        # the prefetch reads s[6:7] before the wait, and its operands change nothing (A-PREFETCH)
        "t_pf_kmwait_after": [(0x1634, "s_wait_kmcnt 0x0", NOP, "s_nop 0"),
                              (0x1644, "s_clause 0x1", WAIT_KMCNT0, "s_wait_kmcnt 0x0")],
    },
    "spf_add_i32": {
        # s_nop 0 in place of s_wait_kmcnt 0 before s_prefetch_data s[2:3] and the loads
        "t_spf_no_kmwait": [(0x1630, "s_wait_kmcnt 0x0", NOP, "s_nop 0")],
        # s_nop 0 in place of s_wait_loadcnt 0 before v_add and the store
        "t_spf_no_loadwait": [(0x1658, "s_wait_loadcnt 0x0", NOP, "s_nop 0")],
    },
    "vopd_i32": {
        # s_nop 0 in place of s_wait_loadcnt 0: the first VOPD pair (v_dual_lshlrev_b32 ::
        # v_dual_min_i32) reads the loads' results v1 (both halves) and v2 (the Y half) early
        "t_vopd_no_loadwait": [(0x1650, "s_wait_loadcnt 0x0", NOP, "s_nop 0")],
    },
    "add3_i32_O0": {
        # s_nop 0 in place of s_wait_xcnt 0: s_load_b64 s[2:3] overwrites the address of three
        # outstanding loads
        "t_no_xcnt": [(0x1668, "s_wait_xcnt 0x0", NOP, "s_nop 0")],
        # s_wait_xcnt 1 in place of s_wait_xcnt 0
        "t_xcnt1": [(0x1668, "s_wait_xcnt 0x0", bytes([0x01, 0x00, 0xC5, 0xBF]), "s_wait_xcnt 0x1")],
        # s_nop 0 in place of the s_wait_kmcnt 0 between the first two loads of s[0:1]
        "t_dup_load": [(0x1628, "s_wait_kmcnt 0x0", NOP, "s_nop 0")],
        # s_nop 0 in place of the s_wait_kmcnt 0 after s_load_b64 s[2:3], s[2:3]
        "t_overlap_nowait": [(0x1674, "s_wait_kmcnt 0x0", NOP, "s_nop 0")],
    },
}


def die(msg):
    sys.stderr.write(f"mutate.py: {msg}\n")
    sys.exit(1)


def pt_loads(data):
    if data[:4] != b"\x7fELF" or data[4] != 2 or data[5] != 1:
        die("not a little-endian ELF64 file")
    phoff = struct.unpack_from("<Q", data, 0x20)[0]
    phentsize, phnum = struct.unpack_from("<HH", data, 0x36)
    loads = []
    for i in range(phnum):
        p_type, _flags, off, vaddr, _paddr, filesz, _memsz, _align = struct.unpack_from(
            "<IIQQQQQQ", data, phoff + i * phentsize)
        if p_type == 1:
            loads.append((vaddr, off, filesz))
    return loads


def file_offset(loads, addr, n):
    for vaddr, off, filesz in loads:
        if vaddr <= addr and addr + n <= vaddr + filesz:
            return addr - vaddr + off
    die(f"no PT_LOAD contains [{addr:#x}, {addr + n:#x})")


DIS_LINE = re.compile(r"^\s+(.*?)\s*//\s*([0-9A-Fa-f]+):\s*([0-9A-Fa-f ]+?)\s*(<[^>]*>)?$")


def dis_lines(path):
    """address -> (text, little-endian bytes of the encoding words)."""
    out = {}
    with open(path) as f:
        for line in f:
            m = DIS_LINE.match(line)
            if not m:
                continue
            text, addr, words = m.group(1), int(m.group(2), 16), m.group(3).split()
            enc = b"".join(struct.pack("<I", int(w, 16)) for w in words)
            out[addr] = (text.strip(), enc)
    return out


def objdump_text(path, addr):
    tool = os.environ.get("LLVM_OBJDUMP",
                          os.path.expanduser("~/llvm-project/build/bin/llvm-objdump"))
    r = subprocess.run([tool, "-d", "--mcpu=gfx1250", path], capture_output=True, text=True)
    if r.returncode != 0:
        die(f"{tool} failed: {r.stderr.strip()}")
    for line in r.stdout.splitlines():
        m = DIS_LINE.match(line)
        if m and int(m.group(2), 16) == addr:
            return m.group(1).strip()
    return "<no instruction at this address>"


def main(argv):
    check = "--check" in argv
    args = [a for a in argv if a != "--check"]
    if len(args) < 2:
        die("usage: mutate.py <fixture dir> <out dir> [--check] [name ...]")
    fixture, outdir, names = args[0], args[1], args[2:]
    kernel = os.path.basename(os.path.normpath(fixture))
    if kernel not in MUTANTS:
        die(f"no mutants for {kernel}")
    table = MUTANTS[kernel]
    for n in names:
        if n not in table:
            die(f"{kernel} has no mutant {n}")
    data = open(os.path.join(fixture, "kernel.hsaco"), "rb").read()
    dis = dis_lines(os.path.join(fixture, "kernel.dis"))
    loads = pt_loads(data)
    os.makedirs(outdir, exist_ok=True)
    for name in names or list(table):
        out = bytearray(data)
        for addr, old_text, new, _ in table[name]:
            if addr not in dis:
                die(f"{name}: kernel.dis has no instruction at {addr:#x}")
            text, enc = dis[addr]
            if not text.startswith(old_text):
                die(f"{name}: kernel.dis at {addr:#x} is '{text}', not '{old_text}'")
            if len(new) != len(enc):
                die(f"{name}: the new encoding has {len(new)} bytes, the old {len(enc)}")
            off = file_offset(loads, addr, len(enc))
            if bytes(data[off:off + len(enc)]) != enc:
                die(f"{name}: the file bytes at offset {off:#x} are not the encoding of kernel.dis")
            out[off:off + len(new)] = new
        path = os.path.join(outdir, f"{name}.hsaco")
        with open(path, "wb") as f:
            f.write(out)
        notes = []
        if check:
            for addr, _, _, want in table[name]:
                got = objdump_text(path, addr)
                if want is not None and not got.startswith(want):
                    die(f"{name}: llvm-objdump shows '{got}' at {addr:#x}, not '{want}'")
                notes.append(f"{addr:#x}: {got}")
        print(f"{name}: {path}" + (f" ({'; '.join(notes)})" if notes else ""))


if __name__ == "__main__":
    main(sys.argv[1:])
