#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Write the launch modules of one elementwise kernel from one template.

usage: gen_ew_launch.py NAME PARAMS
       gen_ew_launch.py --check NAME PARAMS
       gen_ew_launch.py --generate HSACO OUTDIR PREFIX MODULE PARAMS

NAME is a fixture (`fixtures/NAME/kernel.hsaco`); PARAMS is the parameter list, a comma-separated
list of `ptr`, `i32` and `rsrc` (a buffer resource, `ptr addrspace(8)`), for example
`ptr,ptr,ptr,i32`. Run it from any directory.

The script writes four modules under `RjLLVM/Gen/Kernels/<Module>/`, where `<Module>` is NAME in
upper camel case (`xorsub_i32` -> `XorsubI32`). Each imports the one before it, so `lake` checks
them one after the other:

    Hsaco.lean    the bytes of the code object (`scripts/gen_hsaco.py`), constant `hsaco`
    Parse.lean    the constants read from the ELF file (kernel name, `.kd` offset, entry, the
                  PT_LOADs, the metadata note payload, the body words) and the ELF part of the
                  parse (`elf_check`, `RjLLVM.Gen.elfCheck`, one `kernel_rfl`)
    Note.lean     the metadata note payload (`note_check`, one `kernel_rfl`)
    Launch.lean   the metadata entry (`md_check`, `RjLLVM.Gen.mdCheck`, one `kernel_rfl`),
                  `facts : ObjFacts hsaco kernelName params body` (each other fact by
                  `decide +kernel`) and `kernel_launch`, `RjLLVM.Gen.ew_launch` at `facts`

The parse is split in three checks to bound the memory of one kernel evaluation (each check frees
its memory before the next starts).

The text of the modules is the same for every kernel but for the names and the constants. The
script does not prove anything: when a constant is wrong, a check in Lean fails. The script
stops (exit status 1) when the code object is not of the class: not exactly one kernel, or the
text does not start with the common prologue (`RjLLVM.Fill.prologueCode`) or does not end with
`s_endpgm`.

`--check` writes nothing; it fails when a module on disk differs from the generated text.
"""
import pathlib
import struct
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

PROLOGUE = [0xB9800641, 0x00000001, 0xBEC00180, 0x7E000000, 0xEE174040, 0x00040000, 0x00000000]
ENDPGM = 0xBFB00000
PT_LOAD = 1
SHT_SYMTAB = 2
SHT_NOTE = 7
NT_AMDGPU_METADATA = 32


def die(msg):
    sys.exit(f"gen_ew_launch.py: {msg}")


def module_name(name):
    return "".join(part[:1].upper() + part[1:] for part in name.split("_"))


def read_elf(data):
    """The PT_LOADs (offset, vaddr, filesz, memsz, flags), the AMDGPU metadata note payloads
    (offset, size) and the symbols (name, value, size)."""
    if data[:4] != b"\x7fELF":
        die("not an ELF file")
    phoff, shoff = struct.unpack_from("<QQ", data, 0x20)
    phentsize, phnum, shentsize, shnum = struct.unpack_from("<HHHH", data, 0x36)
    loads = []
    for i in range(phnum):
        ptype, flags, off, vaddr, _paddr, filesz, memsz, _align = struct.unpack_from(
            "<IIQQQQQQ", data, phoff + phentsize * i)
        if ptype == PT_LOAD:
            loads.append((off, vaddr, filesz, memsz, flags))
    shdrs = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + shentsize * i) for i in range(shnum)]
    notes = []
    for sh in shdrs:
        if sh[1] != SHT_NOTE:
            continue
        off, end = sh[4], sh[4] + sh[5]
        while off + 12 <= end:
            namesz, descsz, ntype = struct.unpack_from("<III", data, off)
            desc = off + 12 + (namesz + 3) // 4 * 4
            if ntype == NT_AMDGPU_METADATA and data[off + 12:off + 12 + namesz] == b"AMDGPU\0":
                notes.append((desc, descsz))
            off = desc + (descsz + 3) // 4 * 4
    syms = []
    for sh in shdrs:
        if sh[1] != SHT_SYMTAB:
            continue
        strtab = shdrs[sh[6]]
        for j in range(sh[5] // 24):
            st_name, _info, _other, _shndx, value, size = struct.unpack_from(
                "<IBBHQQ", data, sh[4] + 24 * j)
            start = strtab[4] + st_name
            sym = data[start:data.index(b"\0", start)].decode()
            if sym:
                syms.append((sym, value, size))
    return loads, notes, syms


def file_offset(loads, vaddr):
    for off, va, filesz, _memsz, _flags in loads:
        if va <= vaddr < va + filesz:
            return off + (vaddr - va)
    die(f"address {vaddr:#x} is not in a PT_LOAD")


def lean_params(params):
    return "[" + ", ".join("." + p for p in params) + "]"


def words_literal(words, indent, per_line=4):
    rows = []
    for i in range(0, len(words), per_line):
        rows.append(indent + ", ".join(f"0x{w:08X}#32" for w in words[i:i + per_line]))
    return "#[\n" + ",\n".join(rows) + "]"


def spec_literal(load):
    off, vaddr, filesz, memsz, flags = load
    code = "true" if flags & 1 else "false"
    return (f"  {{ off := 0x{off:X}, vaddr := 0x{vaddr:X}, filesz := 0x{filesz:X}, memsz := 0x{memsz:X},"
            f" code := {code} }}")


PARSE = """\
-- SPDX-License-Identifier: MIT
-- Generated by scripts/gen_ew_launch.py {fixture} {params_arg}. Do not edit.
import {prefix}.{mod}.Hsaco
import RjLLVM.Gen.Launch
import RjLLVM.Tactic

/-!
# `{fixture}`: the constants of the code object and the ELF part of the parse

The constants that `scripts/gen_ew_launch.py` reads from `{src_desc}`: the
kernel name, the parameter list, the `.kd` offset, the ELF address of the entry, the
descriptor's entry offset and `COMPUTE_PGM_RSRC3`, the PT_LOADs (`segsOf hsaco specs` is what
`loadToMemory` writes at `0x10000`), the file range of the metadata note payload and the body
words (the text between the common prologue and `s_endpgm`).

`elf_check` is one kernel evaluation of the ELF part of the parse (`RjLLVM.Gen.elfCheck`).
-/

namespace {prefix}.{mod}

open RjIsa RjIsa.Launch RjLLVM.Gen

set_option maxRecDepth 100000

def kernelName : String := "{kernel}"

def params : List Param := {params}

/-- The offset of the `.kd` symbol. -/
def kdOff : Nat := 0x{kd_off:X}

/-- The ELF virtual address of the entry. -/
def entryVaddr : Nat := 0x{entry:X}

/-- The descriptor's entry offset. -/
def eoff : BitVec 64 := 0x{eoff:X}#64

/-- The descriptor's `COMPUTE_PGM_RSRC3`. -/
def rsrc3 : Nat := {rsrc3}

/-- The PT_LOADs. -/
def specs : List SegSpec := [
{segs}]

/-- The file offset and size of the metadata note payload. -/
def noteOff : Nat := 0x{note_off:X}
def noteSize : Nat := 0x{note_size:X}

/-- The body words. -/
def body : Array (BitVec 32) := {body}

-- The default heartbeat limit is too small for this kernel check.
set_option maxHeartbeats 0 in
theorem elf_check :
    elfCheck hsaco kernelName = (true, true, kdOff, some (segsOf hsaco specs), hsaco) := by
  kernel_rfl

end {prefix}.{mod}
"""

NOTE = """\
-- SPDX-License-Identifier: MIT
-- Generated by scripts/gen_ew_launch.py {fixture} {params_arg}. Do not edit.
import {prefix}.{mod}.Parse

/-!
# `{fixture}`: the metadata note

`note_check` is one kernel evaluation of `findMetadataNote`: the payload of the AMDGPU metadata
note is the file range `[noteOff, noteOff + noteSize)`.
-/

namespace {prefix}.{mod}

open RjIsa RjIsa.Launch RjLLVM.Gen

set_option maxRecDepth 100000

-- The default heartbeat limit is too small for this kernel check.
set_option maxHeartbeats 0 in
theorem note_check : findMetadataNote hsaco = some (fastSlice hsaco noteOff noteSize) := by
  kernel_rfl

end {prefix}.{mod}
"""

LAUNCH = """\
-- SPDX-License-Identifier: MIT
-- Generated by scripts/gen_ew_launch.py {fixture} {params_arg}. Do not edit.
import {prefix}.{mod}.Note

/-!
# `{fixture}`: the launch theorem

`md_check` is one kernel evaluation of the metadata entry (`RjLLVM.Gen.mdCheck`). `facts`: the
code object `hsaco` has the facts `RjLLVM.Gen.ObjFacts` asks for: the three parse checks and one
evaluation (`decide +kernel`) per fact about the constants. `kernel_launch` is
`RjLLVM.Gen.ew_launch` at `facts`.
-/

namespace {prefix}.{mod}

open RjIsa RjIsa.Launch RjLLVM.Gen

set_option maxRecDepth 100000

-- The default heartbeat limit is too small for this kernel check.
set_option maxHeartbeats 0 in
theorem md_check :
    mdCheck (fastSlice hsaco noteOff noteSize) kernelName params =
      (true, some (kargSize params), true) := by
  kernel_rfl

def facts : ObjFacts hsaco kernelName params body :=
  ObjFacts.ofCheck kdOff specs entryVaddr eoff rsrc3 noteOff noteSize elf_check note_check
    md_check
    (kdOff_pos := by decide +kernel) (kdIn := by decide +kernel) (kd := by decide +kernel)
    (entry := by decide +kernel) (textIn := by decide +kernel) (words := by decide +kernel)
    (lines := by decide +kernel) (specsOk := by decide +kernel) (pagesIn := by decide +kernel)
    (ksz_pos := by decide +kernel) (ksz_le := by decide +kernel)

/-- The launch theorem of `{fixture}`. -/
theorem kernel_launch {{bases : Nat → Nat}} (h : EWLaunchContract params bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    EWLaunched facts bases bufs args :=
  ew_launch facts h bufs args

end {prefix}.{mod}
"""


def split_templates():
    """The `--generate` form for `rjtv prove`: the constants go to `Defs.lean`, which does not
    import the bytes, so that `rjtv` can check `Parse` (ELF), `Note` (metadata) and the body
    facts of the machine side (which need only `Defs`) at the same time. The registry modules
    keep the one-module form (`PARSE`)."""
    head, rest = PARSE.split("set_option maxRecDepth 100000\n\n", 1)
    consts, check = rest.split("-- The default heartbeat limit", 1)
    defs = (head.replace("import {prefix}.{mod}.Hsaco\n", "").replace("import RjLLVM.Tactic\n", "")
            .replace("the constants of the code object and the ELF part of the parse",
                     "the constants of the code object")
            .replace("`elf_check` is one kernel evaluation of the ELF part of the parse "
                     "(`RjLLVM.Gen.elfCheck`).\n", "")
            + "set_option maxRecDepth 100000\n\n" + consts.rstrip("\n") + "\n\nend {prefix}.{mod}\n")
    parse = (head.replace("import RjLLVM.Gen.Launch\n", "import {prefix}.{mod}.Defs\n")
             .replace("the constants of the code object and the ELF part of the parse",
                      "the ELF part of the parse")
             + "set_option maxRecDepth 100000\n\n-- The default heartbeat limit" + check)
    note = NOTE.replace("import {prefix}.{mod}.Parse\n",
                        "import {prefix}.{mod}.Hsaco\nimport {prefix}.{mod}.Defs\nimport RjLLVM.Tactic\n")
    launch = LAUNCH.replace("import {prefix}.{mod}.Note\n",
                            "import {prefix}.{mod}.Parse\nimport {prefix}.{mod}.Note\n")
    return defs, parse, note, launch


def render(fixture, params, src=None, prefix="RjLLVM.Gen.Kernels", mod=None, src_desc=None,
           split=False):
    if src is None:
        src = ROOT / "fixtures" / fixture / "kernel.hsaco"
    data = src.read_bytes()
    loads, notes, syms = read_elf(data)
    if len(notes) != 1:
        die(f"{src}: expected one AMDGPU metadata note, found {len(notes)}")
    note_off, note_size = notes[0]
    kds = [(s, v) for s, v, _ in syms if s.endswith(".kd")]
    if len(kds) != 1:
        die(f"{src}: expected one .kd symbol, found {len(kds)}")
    kernel = kds[0][0][:-3]
    kd_off = kds[0][1]
    funcs = [(v, size) for s, v, size in syms if s == kernel]
    if len(funcs) != 1:
        die(f"{src}: no symbol {kernel}")
    entry, size = funcs[0]
    if size % 4 != 0 or size == 0:
        die(f"{src}: the size of {kernel} is {size}")
    toff = file_offset(loads, entry)
    words = list(struct.unpack_from(f"<{size // 4}I", data, toff))
    if words[:len(PROLOGUE)] != PROLOGUE:
        die(f"{src}: the text does not start with the common prologue")
    if words[-1] != ENDPGM:
        die(f"{src}: the text does not end with s_endpgm")
    body = words[len(PROLOGUE):-1]
    kdo = file_offset(loads, kd_off)
    eoff = struct.unpack_from("<Q", data, kdo + 16)[0]
    rsrc3 = struct.unpack_from("<I", data, kdo + 44)[0]
    if mod is None:
        mod = module_name(fixture)
    if src_desc is None:
        src_desc = f"fixtures/{fixture}/kernel.hsaco"
    fields = dict(prefix=prefix, src_desc=src_desc,
        fixture=fixture, params_arg=",".join(params), mod=mod, kernel=kernel,
        params=lean_params(params), kd_off=kd_off, note_off=note_off, note_size=note_size, entry=entry, eoff=eoff, rsrc3=rsrc3,
        segs=",\n".join(spec_literal(ld) for ld in loads),
        body=words_literal(body, "    "))
    if split:
        defs, parse, note, launch = split_templates()
        out = {
            "Defs.lean": defs.format(**fields),
            "Parse.lean": parse.format(**fields),
            "Note.lean": note.format(**fields),
            "Launch.lean": launch.format(**fields),
        }
    else:
        out = {
            "Parse.lean": PARSE.format(**fields),
            "Note.lean": NOTE.format(**fields),
            "Launch.lean": LAUNCH.format(**fields),
        }
    meta = {"kernel": kernel, "module": f"{prefix}.{mod}", "body": body}
    return mod, src, out, meta


def generate(argv):
    """`--generate HSACO OUTDIR PREFIX MODULE PARAMS`: the modules of the code object `HSACO`
    under `OUTDIR/<PREFIX as path>/MODULE/`, and `OUTDIR/meta.json` (the kernel name, the module
    and the body words). `rjtv prove` uses this form; `HSACO` must be a file name in the current
    directory, so that the generated text does not depend on the caller's paths."""
    import json
    if len(argv) != 5:
        sys.exit(__doc__)
    hsaco, outdir, prefix, mod, params_arg = argv
    params = params_arg.split(",")
    if not params or any(p not in ("ptr", "i32", "rsrc") for p in params):
        die(f"PARAMS must be a comma-separated list of ptr, i32 and rsrc: {params_arg}")
    if "/" in hsaco:
        die("HSACO must be a file name in the current directory")
    _, _, out, meta = render(meta_name(hsaco), params, src=pathlib.Path(hsaco), prefix=prefix, mod=mod,
                             src_desc=hsaco, split=True)
    moddir = pathlib.Path(outdir).joinpath(*prefix.split("."), mod)
    moddir.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, str(ROOT / "scripts" / "gen_hsaco.py"), hsaco,
                    str(moddir / "Hsaco.lean"), f"{prefix}.{mod}", "hsaco"], check=True)
    for f, text in out.items():
        (moddir / f).write_text(text)
    (pathlib.Path(outdir) / "meta.json").write_text(json.dumps(meta) + "\n")


def meta_name(hsaco):
    return pathlib.Path(hsaco).stem


def main(argv):
    if argv and argv[0] == "--generate":
        generate(argv[1:])
        return
    check = False
    if argv and argv[0] == "--check":
        check = True
        argv = argv[1:]
    if len(argv) != 2:
        sys.exit(__doc__)
    fixture, params_arg = argv
    params = params_arg.split(",")
    if not params or any(p not in ("ptr", "i32", "rsrc") for p in params):
        die(f"PARAMS must be a comma-separated list of ptr, i32 and rsrc: {params_arg}")
    mod, src, out, _ = render(fixture, params)
    outdir = ROOT / "RjLLVM" / "Gen" / "Kernels" / mod
    ns = f"RjLLVM.Gen.Kernels.{mod}"
    if check:
        tmp = pathlib.Path("/tmp") / f"gen_ew_launch_{mod}_Hsaco.lean"
        subprocess.run([sys.executable, str(ROOT / "scripts" / "gen_hsaco.py"), str(src.relative_to(ROOT)), str(tmp),
                        ns, "hsaco"], check=True, cwd=ROOT)
        out = dict(out, **{"Hsaco.lean": tmp.read_text()})
        tmp.unlink()
        bad = [f for f, text in out.items() if not (outdir / f).exists() or (outdir / f).read_text() != text]
        if bad:
            die(f"{outdir}: differs from the generated text: {', '.join(sorted(bad))}")
        return
    outdir.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, str(ROOT / "scripts" / "gen_hsaco.py"),
                    str(src.relative_to(ROOT)), str((outdir / "Hsaco.lean").relative_to(ROOT)), ns,
                    "hsaco"], check=True, cwd=ROOT)
    for f, text in out.items():
        (outdir / f).write_text(text)
    print(f"wrote {outdir.relative_to(ROOT)}/{{Hsaco,Parse,Note,Launch}}.lean")


if __name__ == "__main__":
    main(sys.argv[1:])
