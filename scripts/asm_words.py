#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Read the instruction words of one kernel, for `rjtv prove` on the assembly path.

usage: asm_words.py --asm KERNEL.s --kernel NAME
       asm_words.py --hsaco KERNEL.hsaco --kernel NAME

`--asm`: assemble KERNEL.s with the pinned `llvm-mc` (`-triple=amdgcn-amd-amdhsa -mcpu=gfx1250
-mattr=+wavefrontsize32 -filetype=obj`) and read the bytes of the function symbol NAME from
its section in the object file. The assembler is a trusted component: the certificate is about
the words it gives. The pinned `llvm-mc` is `$RJTV_LLVM_MC`, else `$LLVM_BIN/llvm-mc`, else
`$HOME/llvm-project/build/bin/llvm-mc` (the toolchain of `scripts/mk_fixture.sh`). It must be
built from the LLVM revision in `scripts/llvm-mc.pin` (read from `include/llvm/Support/
VCSRevision.h` of its build tree); otherwise the script stops.

`--hsaco`: read the bytes of the symbol NAME from the code object (its section, at the symbol's
address). This extraction is trusted: no proof relates the words to the ELF file.

The words are the `st_size` bytes of the symbol, little-endian 32-bit words. The script stops
(exit status 1, one line on stderr) when the file is not an ELF64 little-endian file, has no
function symbol NAME, the size is not a multiple of 4, or (object file) a relocation applies to
the symbol's bytes.

Output (stdout): one JSON object: `kernel`, `origin` (`asm` or `hsaco`), `words` (numbers),
`file` (the input path and sha256) and `tool` (`asm`: the assembler path, version line, LLVM
revision, sha256 and arguments; `hsaco`: the extraction rule).
"""
import hashlib
import json
import os
import pathlib
import struct
import subprocess
import sys
import tempfile

MC_ARGS = ["-triple=amdgcn-amd-amdhsa", "-mcpu=gfx1250", "-mattr=+wavefrontsize32",
           "-filetype=obj"]
SHT_SYMTAB = 2
SHT_RELA = 4
SHT_REL = 9
SHT_DYNSYM = 11
STT_FUNC = 2


def die(msg):
    sys.exit(f"asm_words.py: {msg}")


def sha256(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def mc_path():
    p = os.environ.get("RJTV_LLVM_MC")
    if p:
        return p
    b = os.environ.get("LLVM_BIN")
    if b:
        return os.path.join(b, "llvm-mc")
    return os.path.join(os.path.expanduser("~"), "llvm-project", "build", "bin", "llvm-mc")


def pinned_revision():
    pin = pathlib.Path(__file__).resolve().parent / "llvm-mc.pin"
    for ln in pin.read_text().splitlines():
        ln = ln.strip()
        if ln and not ln.startswith("#"):
            return ln
    die(f"{pin} has no revision")


def mc_revision(mc):
    vcs = pathlib.Path(os.path.realpath(mc)).parent.parent / "include" / "llvm" / "Support" / \
        "VCSRevision.h"
    try:
        for ln in vcs.read_text().splitlines():
            if ln.startswith('#define LLVM_REVISION R"(') and ln.endswith(')"'):
                return ln[len('#define LLVM_REVISION R"('):-2]
    except OSError:
        pass
    return None


def sections(data):
    if data[:4] != b"\x7fELF":
        die("not an ELF file")
    if data[4] != 2 or data[5] != 1:
        die("not an ELF64 little-endian file")
    shoff = struct.unpack_from("<Q", data, 0x28)[0]
    shentsize, shnum = struct.unpack_from("<HH", data, 0x3A)
    out = []
    for i in range(shnum):
        (name, stype, flags, addr, off, size, link, info, align,
         entsize) = struct.unpack_from("<IIQQQQIIQQ", data, shoff + shentsize * i)
        out.append({"type": stype, "addr": addr, "off": off, "size": size, "link": link,
                    "info": info, "entsize": entsize})
    return out


def cstr(data, off):
    end = data.index(b"\0", off)
    return data[off:end].decode("utf-8", "replace")


def find_symbol(data, shdrs, name):
    """The (section index, value, size) of the function symbol `name`."""
    for sh in shdrs:
        if sh["type"] not in (SHT_SYMTAB, SHT_DYNSYM) or sh["entsize"] == 0:
            continue
        strtab = shdrs[sh["link"]]
        for j in range(sh["size"] // sh["entsize"]):
            st_name, st_info, _other, st_shndx, st_value, st_size = struct.unpack_from(
                "<IBBHQQ", data, sh["off"] + j * sh["entsize"])
            if st_info & 0xF != STT_FUNC:
                continue
            if cstr(data, strtab["off"] + st_name) == name:
                return st_shndx, st_value, st_size
    die(f"no function symbol {name}")


def words_of(data, name, relocatable):
    shdrs = sections(data)
    shndx, value, size = find_symbol(data, shdrs, name)
    if shndx == 0 or shndx >= len(shdrs):
        die(f"the symbol {name} is not defined in a section")
    sec = shdrs[shndx]
    start = value if relocatable else value - sec["addr"]
    if size == 0 or size % 4 != 0:
        die(f"the symbol {name} has size {size}, not a positive multiple of 4")
    if start < 0 or start + size > sec["size"]:
        die(f"the symbol {name} is outside its section")
    if relocatable:
        for sh in shdrs:
            if sh["type"] in (SHT_RELA, SHT_REL) and sh["info"] == shndx and sh["entsize"]:
                for j in range(sh["size"] // sh["entsize"]):
                    r_off = struct.unpack_from("<Q", data, sh["off"] + j * sh["entsize"])[0]
                    if start <= r_off < start + size:
                        die(f"a relocation applies to the bytes of {name} at offset {r_off:#x}")
    off = sec["off"] + start
    return list(struct.unpack_from(f"<{size // 4}I", data, off))


def main(argv):
    args = dict(zip(argv[::2], argv[1::2]))
    if len(argv) != 4 or "--kernel" not in args or not ({"--asm", "--hsaco"} & args.keys()):
        die("usage: asm_words.py (--asm KERNEL.s | --hsaco KERNEL.hsaco) --kernel NAME")
    name = args["--kernel"]
    if "--asm" in args:
        src = args["--asm"]
        mc = mc_path()
        if not os.path.isfile(mc):
            die(f"the pinned llvm-mc {mc} does not exist (set RJTV_LLVM_MC)")
        rev, pin = mc_revision(mc), pinned_revision()
        if rev != pin:
            die(f"the llvm-mc {mc} is built from revision {rev or '(unknown)'}, not the pinned "
                f"revision {pin} (scripts/llvm-mc.pin)")
        ver = subprocess.run([mc, "--version"], capture_output=True, text=True).stdout
        version = next((ln.strip() for ln in ver.splitlines() if "LLVM version" in ln), "?")
        with tempfile.TemporaryDirectory() as tmp:
            obj = os.path.join(tmp, "kernel.o")
            r = subprocess.run([mc, *MC_ARGS, src, "-o", obj], capture_output=True, text=True)
            if r.returncode != 0:
                first = next((ln for ln in r.stderr.splitlines() if ln.strip()), "")
                die(f"llvm-mc rejects {src}: {first}")
            data = pathlib.Path(obj).read_bytes()
        words = words_of(data, name, relocatable=True)
        tool = {"kind": "assembler", "path": os.path.realpath(mc), "version": version,
                "revision": rev, "sha256": sha256(mc), "args": MC_ARGS}
        origin = "asm"
    else:
        src = args["--hsaco"]
        data = pathlib.Path(src).read_bytes()
        words = words_of(data, name, relocatable=False)
        tool = {"kind": "extraction",
                "rule": "the st_size bytes of the function symbol in its section, at the "
                        "symbol's address; read without proof"}
        origin = "hsaco"
    print(json.dumps({"kernel": name, "origin": origin, "words": words,
                      "file": {"path": src, "sha256": sha256(src)}, "tool": tool}))


if __name__ == "__main__":
    main(sys.argv[1:])
