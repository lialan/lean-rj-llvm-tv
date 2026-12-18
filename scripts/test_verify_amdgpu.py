# SPDX-License-Identifier: MIT
"""Local controls for the FileCheck slice extractor and Lean proof gate."""

import sys
import tempfile
import unittest
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from subprocess import CompletedProcess
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import verify_amdgpu as verifier  # noqa: E402


def fixture(op):
    return f"""; RUN: llc -mtriple=amdgcn < %s | FileCheck %s
define i32 @f(i32 %x) {{
; CHECK-LABEL: f:
; CHECK-NEXT: {op}
  ret i32 %x
}}
"""


def checked_assembly(text, target="amdgpu12.50-unknown-unknown-unknown-gfx1250"):
    ops = [line.split(": ", 1)[1] for line in text.splitlines() if line.startswith("; CHECK-NEXT:")]
    return "\n".join([f'.amd_amdgpu_isa "{target}"', "f:", *ops, ".Lfunc_end0:"])


class SliceTests(unittest.TestCase):
    def test_standalone_toolchain(self):
        with tempfile.TemporaryDirectory() as directory:
            model = Path(directory)
            pin = model / "lean-toolchain"
            pin.write_text("leanprover/lean4:stable")
            with self.assertRaisesRegex(ValueError, "ISA toolchain"):
                verifier.check_toolchain(model)
            pin.write_text(verifier.TOOLCHAIN + "\n")
            with patch.object(verifier.subprocess, "check_output", return_value="0" * 40):
                with self.assertRaisesRegex(ValueError, "Lean compiler"):
                    verifier.check_toolchain(model)
            with patch.object(verifier.subprocess, "check_output", return_value=verifier.LEAN_COMMIT):
                verifier.check_toolchain(model)

    def test_abi_roundtrip(self):
        text = """// RUN: llvm-mc -triple=amdgpu9.00-amd-amdhsa -filetype=asm %s | FileCheck --check-prefix=ASM %s
// RUN: llvm-mc -triple=amdgpu9.00-amd-amdhsa -filetype=obj %s | llvm-readobj -r --sections --section-data --string-dump=.amdgpu.strtab - | FileCheck --check-prefix=OBJ %s
.amdgpu_info helper
.amdgpu_private_segment_size 16
.amdgpu_occupancy 8
.end_amdgpu_info
"""
        field = ".amdgpu_occupancy 8\n"
        legacy = text.replace(field, "")
        self.assertIsNone(next(verifier.abi_roundtrip(text, None))[3])
        with patch.object(verifier, "abi_tool") as tool:

            def probe(source, assembly, payload):
                dump = f"""Name: .amdgpu.info (2)
  SectionData (
    0000: 01080000 00000000 00000204 00000000 |................|
    0010: 03040000 00000404 00000000 06041000 |................|
    0020: 0000{payload} |..|
  )"""
                tool.side_effect = [
                    CompletedProcess([], 0, assembly.encode(), b""),
                    CompletedProcess([], 0, b"object", b""),
                    CompletedProcess([], 0, dump.encode(), b""),
                ]
                return next(verifier.abi_roundtrip(source, ROOT))[3]

            good = probe(text, text, "0B0408000000")
            absent = probe(legacy, legacy, "")
            self.assertEqual(good[-1], ("abi_roundtrip", 8, (11, 4, 8, 0, 0, 0)))
            self.assertIsNone(probe(legacy, text, ""))
            self.assertIsNone(probe(text, legacy, "0B0408000000"))
            self.assertIsNone(probe(text, text, "0B0408"))
            self.assertIsNone(probe(text, text, "0B04080000000B0408000000"))
            bad = probe(legacy, legacy, "0B0400000000")
        self.check_proofs(
            [good[-1], absent[-1]], [bad[-1], ("abi_roundtrip", 8, (11, 4, 0, 0, 0, 8))]
        )

    def test_abi_records(self):
        blocks = [
            [
                ".amdgpu_info a",
                ".amdgpu_private_segment_size 16",
                ".amdgpu_occupancy 8",
                '.amdgpu_indirect_call "vi"',
                ".end_amdgpu_info",
            ],
            [
                ".amdgpu_info b",
                ".amdgpu_private_segment_size 12",
                '.amdgpu_typeid "vi"',
                ".end_amdgpu_info",
            ],
        ]
        dump = """Name: .amdgpu.info (34)
  SectionData (
    0000: 01080000 00000000 00000204 00000000 |................|
    0010: 03040000 00000404 00000000 06041000 |................|
    0020: 00000B04 08000000 09040100 00000108 |................|
    0030: 00000000 00000000 02040000 00000304 |................|
    0040: 00000000 04040000 00000604 0C000000 |................|
    0050: 0A040100 0000                       |......|
  )
Name: .amdgpu.strtab (85)
  SectionData (
    0000: 00766900 |.vi.|
  )
  Section (4) .rela.amdgpu.info {
    0x2 R_AMDGPU_ABS64 a 0x0
    0x30 R_AMDGPU_ABS64 b 0x0
  }
"""
        with patch.object(verifier, "abi_tool") as tool:

            def probe(text):
                tool.side_effect = [
                    CompletedProcess([], 0, b"obj", b""),
                    CompletedProcess([], 0, text.encode(), b""),
                ]
                return verifier.abi_records(blocks, ROOT)[-1]

            good = probe(dump)
            wrong_size = probe(dump.replace("0C000000", "00000000"))
            wrong_occupancy = probe(dump.replace("08000000 0904", "09000000 0904"))
            for old, new in (
                ("0x30", "0x31"),
                ("b 0x0", "a 0x0"),
                ("00766900", "00766900766900"),
            ):
                with self.assertRaises(ValueError):
                    probe(dump.replace(old, new))
            tool.reset_mock()
            blocks[0].insert(1, '.include "other.s"')
            with self.assertRaises(ValueError):
                probe(dump)
            tool.assert_not_called()
        self.check_proofs([good], [wrong_size, wrong_occupancy])

    def test_abi_range(self):
        text = """// RUN: not llvm-mc -triple=amdgpu9.00-amd-amdhsa %s -filetype=null 2>&1 | FileCheck %s
.amdgpu_info f_truncated
    .amdgpu_occupancy 4294967300
// CHECK: :[[@LINE-1]]:{{[0-9]+}}: error: expected .amdgpu_occupancy in the range [1, 10]
"""
        error = b"<stdin>:2:23: error: expected .amdgpu_occupancy in the range [1, 10]"
        with patch.object(verifier, "abi_tool") as tool:
            tool.return_value = CompletedProcess([], 1, stderr=error)
            (row,) = verifier.abi_range(text, ROOT)
            self.assertIn(b"4294967300", tool.call_args.args[-1])
            self.assertEqual(row[3][-1], ("abi_range", 4294967300))
            for code, message in [
                (0, b""),
                (1, error.replace(b":2:", b":3:")),
                (1, error.replace(b"10", b"16")),
            ]:
                tool.return_value = CompletedProcess([], code, stderr=message)
                self.assertIsNone(next(verifier.abi_range(text, ROOT))[3])
            for changed in [
                text.replace("9.00", "12.00"),
                text.replace("4294967300", "9223372036854775808"),
            ]:
                with self.assertRaises(ValueError):
                    list(verifier.abi_range(changed, ROOT))
        self.check_proofs(
            [row[3][-1], ("abi_range", -1), ("abi_range", 0), ("abi_range", 11)],
            [("abi_range", 10)],
        )

    def test_abi_flags(self):
        text = """; RUN: split-file %s %t
; RUN: llvm-as --disable-output < %t/large.ll
; RUN: not llvm-as --disable-output < %t/truncated.ll 2>&1 | FileCheck %s --check-prefix=TYPE
; TYPE: 'amdgpu_abi_waves_per_eu' module flag must have a constant i32 value
;--- large.ll
!llvm.module.flags = !{!0}
!0 = !{i32 1, !"amdgpu_abi_waves_per_eu", i32 999}
;--- truncated.ll
!llvm.module.flags = !{!0}
!0 = !{i32 1, !"amdgpu_abi_waves_per_eu", i64 4294967298}
"""
        self.assertTrue(all(r[3] is None for r in verifier.abi_flags(text, None)))
        with patch.object(verifier, "abi_tool") as tool:
            tool.side_effect = [
                CompletedProcess([], 0, stderr=b""),
                CompletedProcess(
                    [], 1, stderr=text.split("; TYPE: ")[1].splitlines()[0].encode()
                ),
            ]
            rows = list(verifier.abi_flags(text, ROOT))
            self.assertEqual(
                [r[:2] for r in rows], [("large.ll", 2), ("truncated.ll", 3)]
            )
            self.assertIn(b"i64 4294967298", tool.call_args.args[-1])
            tool.side_effect = None
            tool.return_value = CompletedProcess([], 1, stderr=b"unrelated error")
            self.assertTrue(all(r[3] is None for r in verifier.abi_flags(text, ROOT)))
            with self.assertRaisesRegex(ValueError, "split"):
                list(verifier.abi_flags(text.replace("large.ll", "absent.ll", 1), ROOT))
        self.check_proofs(
            [r[3][-1] for r in rows]
            + [("abi_flag", 7, 32, "MERGE"), ("abi_flag", 1, 0, "TYPE")],
            [("abi_flag", 1, 64, "OK")],
        )

    def test_changed_configuration(self):
        before = fixture("v_mov_b32_e32 v0, v0")
        with self.assertRaisesRegex(ValueError, "RUN"):
            list(verifier.cases(before, before.replace("llc ", "llc -O0 ")))

    def test_local_dag_checks(self):
        first = fixture("v_mov_b32_e32 v0, v0")
        second = first[first.index("define"):].replace("@f(", "@g(").replace("f:", "g:")
        ordered = first + second
        dag = ordered.replace("CHECK-NEXT:", "CHECK-DAG:", 1)
        changed = first + second.replace("v0, v0", "v1, v0")
        for a, b in [(dag, changed), (changed, dag)]:
            blocked, other = verifier.cases(a, b)
            self.assertEqual(blocked[0], "f")
            self.assertIsNone(blocked[3])
            self.assertIn("DAG", blocked[4])
            self.assertEqual(other[0], "g")
            self.assertNotIn("DAG", other[4])
        with self.assertRaisesRegex(ValueError, "directive"):
            verifier.parse(dag)

    def test_mismatched_label(self):
        with self.assertRaisesRegex(ValueError, "label"):
            verifier.parse(fixture("s_endpgm").replace("LABEL: f:", "LABEL: g:"))

    def test_unsupported(self):
        before = fixture("v_mov_b32_e32 v0, v0")
        for op in [
            "v_mov_b32_e32 v1, v0",
            "v_fake v0, v1",
            "v_xor_b32_e32 v0, v0, v1.l",
        ]:
            (case,) = verifier.cases(before, fixture(op))
            self.assertIsNone(case[3])

    def test_extra_result(self):
        with self.assertRaisesRegex(ValueError, "independent"):
            verifier.changed(
                ["s_mov_b32 s1, 0", "s_and_b32 s0, 1, s0"],
                ["s_mov_b32 s1, 1", "s_and_b32 s0, s0, 1"],
            )

    def test_comment(self):
        totals = Counter({("changed", "PROVED"): 2, ("added", "NATIVE"): 1})
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            verifier.comment(
                out, "a" * 40, "b" * 40, Counter({("added", "UNKNOWN"): 1})
            )
            self.assertFalse((out / "PR-comment.md").exists())
        draft = verifier.render_comment(
            ROOT / "docs/PR-comment-template.md", "a" * 40, "b" * 40, totals, "c" * 40
        )
        self.assertIn("2/2 changed sequences", draft)
        self.assertIn("0/1 added cases", draft)
        self.assertIn("using native evaluation", draft)
        self.assertIn(f"--base {'a'*40} --head {'b'*40}", draft)
        self.assertIn(f"lean-rj-llvm-tv/{'c'*40}/scripts/verify_amdgpu.py", draft)
        self.assertIn("elan toolchain install leanprover/lean4:v4.37.0", draft)
        self.assertIn("`lake` is on your `PATH`", draft)
        self.assertIn("only `.ll` files", draft)
        intro = draft.split("**Here are the results**")[0]
        self.assertIn("`.mir` files are outside the proof", intro)
        self.assertIn("old and new", intro)
        self.assertIn("IR operation", intro)
        self.assertNotIn("**Scope**", draft)
        self.assertNotIn("<details>", draft)
        self.assertIn("exit status 1", draft)
        self.assertTrue(
            draft.rstrip().endswith("added NATIVE 1\nchanged PROVED 2\n```")
        )

    def test_pinned_reproduction(self):
        revision = "c" * 40
        draft = verifier.render_comment(
            ROOT / "docs/PR-comment-template.md",
            "a" * 40, "b" * 40, Counter({("changed", "PROVED"): 1}), revision,
        )
        self.assertEqual(verifier.TOOLCHAIN, (ROOT / "lean-toolchain").read_text().strip())
        self.assertIn(f"elan toolchain install {verifier.TOOLCHAIN}", draft)
        path = f"{revision}/scripts/verify_amdgpu.py"
        self.assertIn(f"https://github.com/lialan/lean-rj-llvm-tv/blob/{path}", draft)
        self.assertIn(f"curl -fsSL https://raw.githubusercontent.com/lialan/lean-rj-llvm-tv/{path}", draft)

    def test_load_comment(self):
        draft = verifier.render_comment(
            ROOT / "docs/PR-comment-template.md",
            "a" * 40,
            "b" * 40,
            Counter({("load", "PROVED"): 26, ("changed", "UNKNOWN"): 16}),
            "c" * 40,
        )
        self.assertIn("same completed 16-bit reads", draft)
        self.assertIn("16 unchecked changed cases", draft)
        self.assertNotIn("for all matching inputs", draft)

    def test_complete_comment(self):
        draft = verifier.render_comment(
            ROOT / "docs/PR-comment-template.md",
            "a" * 40,
            "b" * 40,
            Counter({("changed", "PROVED"): 2}),
            "c" * 40,
        )
        self.assertIn("only `.ll` files", draft)
        self.assertIn("exit status 0", draft)
        self.assertIn("changed PROVED 2", draft)

    def test_bfe64(self):
        vector = """define i64 @f(i64 %x) {
  %y = call i64 @llvm.amdgcn.sbfe.i64(i64 %x, i32 104, i32 8)
  ret i64 %y
}"""
        scalar = """define amdgpu_kernel void @g(ptr addrspace(1) %out, i64 %x) {
  %y = call i64 @llvm.amdgcn.ubfe.i64(i64 %x, i32 72, i32 8)
  store i64 %y, ptr addrspace(1) %out, align 8
  ret void
}"""
        ops = [
            "v_ashr_i64 v[0:1], v[0:1], 40",
            "v_bfe_i32 v0, v0, 0, 8",
            "v_ashrrev_i32_e32 v1, 31, v0",
        ]
        kernel = [
            "s_load_dwordx4 s[0:3], s[4:5], 0x0",
            "s_bfe_u64 s[4:5], s[2:3], 0x80008",
            "v_mov_b32_e32 v0, s4",
            "v_mov_b32_e32 v1, s5",
            "buffer_store_dwordx2 v[0:1], off, s[0:3], 0",
            "s_endpgm",
        ]
        proofs = {
            verifier.added(vector, ops)[-1]: "case1",
            verifier.added(scalar, kernel)[-1]: "case2",
        }
        run = "; RUN: llc -global-isel -mtriple=amdgpu6.00-amd-amdpal -amdgpu-load-store-vectorizer=0 < %s"
        target = '"amdgpu6.00-amd-amdpal-unknown-gfx600"'
        expected = [kernel[0], "s_waitcnt lgkmcnt(0)", *kernel[1:]]
        asm = f".amdgcn_target {target}\ng:\n" + "\n".join(expected)
        asm += f"\n.Lfunc_end0:\n.amd_amdgpu_isa {target}\n"
        self.assertEqual(verifier.added_bfe_output(asm, "g", run, True, expected), expected)
        with self.assertRaisesRegex(ValueError, "unexpected BFE kernel"):
            verifier.added_bfe_output(asm.replace("v1, s5", "v1, s4"), "g", run, True, expected)
        # Masking with 31 loses bit 5. Copying the low word twice
        # corrupts the upper half of the stored value.
        ops[0] = ops[0].replace(", 40", ", 8")
        proofs[verifier.added(vector, ops)[-1]] = "case3"
        kernel[3] = "v_mov_b32_e32 v1, s4"
        proofs[verifier.added(scalar, kernel)[-1]] = "case4"
        with self.assertRaisesRegex(ValueError, "missing store data"):
            verifier.added(scalar, kernel[:3] + kernel[4:])
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(
            StringIO()
        ), patch.object(
            verifier,
            "prepare_model",
            return_value=ROOT,
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "PROVED"},
            )

    def test_load_results(self):
        prefix = [
            "buffer_load_u16 v0, v0, s[0:3], 0 offen",
            "buffer_load_u16 v1, v1, s[0:3], 0 offen offset:2",
        ]
        mask = ["s_waitcnt vmcnt(1)", "v_and_b32_e32 v0, 0xffff, v0"]
        suffix = ["s_waitcnt vmcnt(0)", "v_lshl_or_b32 v0, v1, 16, v0"]
        kind, _ = verifier.compare_slices(prefix + mask + suffix, prefix + suffix)
        self.assertEqual(kind, "load")
        for bad in [
            [prefix[0].replace("u16", "i16"), prefix[1]],
            prefix + ["v_mov_b32_e32 v0, v2"],
            prefix[::-1],
        ]:
            with self.assertRaises(ValueError):
                verifier.changed(bad + mask + suffix, bad + suffix)

        before = [
            "v_mov_b32_e32 v1, 0",
            "global_load_short_d16 v1, v0, s[2:3]",
            "s_waitcnt vmcnt(0)",
            "v_mov_b32_e32 v0, v1",
        ]
        after = ["global_load_ushort v0, v0, s[2:3]", before[2]]
        self.assertEqual(verifier.compare_slices(before, after)[0], "load")
        for old, new in [
            (["v_mov_b32_e32 v1, 1"] + before[1:], after),
            (before, [after[0] + " offset:2", after[1]]),
            (before, [after[0], "s_waitcnt vmcnt(1)"]),
        ]:
            with self.assertRaises(ValueError):
                verifier.changed(old, new)

    def test_exec_save(self):
        save = "s_mov_b32 s2, exec_lo"
        read = "v_mov_b64_e32 v[0:1], s[2:3]"
        overwrite = "s_load_b64 s[2:3], s[4:5], 0x24"
        verifier.exec_save(save, [overwrite, read, "s_endpgm"])
        for tail in [
            [read, overwrite],
            ["v_mov_b32_e32 v0, s[[[REG]]]"],
            ["s_mov_b32 s2, s2"],
            ["s_cbranch_execz .LBB0_1", overwrite, ".LBB0_2:"],
        ]:
            with self.assertRaises(ValueError):
                verifier.exec_save(save, tail + ["s_endpgm"])

    def test_dynamic_width(self):
        ir = """define amdgpu_kernel void @f(ptr addrspace(1) %out, i32 %x, i32 %w) {
  %r = call i32 @llvm.amdgcn.ubfe.i32(i32 %x, i32 123, i32 %w)
  store i32 %r, ptr addrspace(1) %out, align 4
  ret void
}"""
        ops = [
            "s_load_dwordx4 s[0:3], s[4:5], 0x0",
            "s_lshl_b32 s3, s3, 16",
            "s_or_b32 s3, 27, s3",
            "s_bfe_u32 s3, s2, s3",
            "v_mov_b32_e32 v0, s3",
            "buffer_store_dword v0, off, s[0:3], 0",
        ]
        with self.assertRaisesRegex(ValueError, "width may differ at 32"):
            verifier.added(ir, ops)

    def test_added_bfe_output(self):
        text = """; RUN: llc -mtriple=amdgpu6.00 < %s | FileCheck %s
; CHECK-LABEL: {{^}}f:
; CHECK: v_bfe_i32 v0, v0, 8, 8
define i32 @f(i32 %x) {
  %r = call i32 @llvm.amdgcn.sbfe.i32(i32 %x, i32 72, i32 8)
  ret i32 %r
}"""
        asm = """.amd_amdgpu_isa "amdgpu6.00-unknown-unknown-unknown-gfx600"
f:
  s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)
  v_bfe_i32 v0, v0, 8, 8
  s_setpc_b64 s[30:31]
.Lfunc_end0:
"""
        (row,) = verifier.cases("", text, lambda _: [asm])
        self.assertIsNotNone(row[3])
        for bad in (
            asm.replace("gfx600", "gfx802"),
            asm.replace("8, 8", "9, 8"),
            asm.replace("s_setpc", "v_mov_b32_e32 v0, 0\n  s_setpc"),
            asm.replace("s[30:31]", "s[0:1]"),
        ):
            self.assertIsNone(next(verifier.cases("", text, lambda _: [bad]))[3])

    def test_bfe_width_witness(self):
        def kernel(sign, offset):
            op = "i" if sign == "s" else "u"
            return f"""; RUN: llc -global-isel -mtriple=amdgpu6.00-amd-amdpal < %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(1) %out, i32 %x, i32 %w) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_dwordx4 s[0:3], s[4:5], 0x0
; CHECK-NEXT: s_waitcnt lgkmcnt(0)
; CHECK-NEXT: s_lshl_b32 s3, s3, 16
; CHECK-NEXT: s_or_b32 s3, {offset}, s3
; CHECK-NEXT: s_bfe_{op}32 s3, s2, s3
; CHECK-NEXT: s_mov_b32 s2, -1
; CHECK-NEXT: v_mov_b32_e32 v0, s3
; CHECK-NEXT: s_mov_b32 s3, 0xf000
; CHECK-NEXT: buffer_store_dword v0, off, s[0:3], 0
; CHECK-NEXT: s_endpgm
  %r = call i32 @llvm.amdgcn.{sign}bfe.i32(i32 %x, i32 123, i32 %w)
  store i32 %r, ptr addrspace(1) %out, align 4
  ret void
}}"""

        proofs = {}
        for i, sign in enumerate(("s", "u"), 1):
            old, new = kernel(sign, 59), kernel(sign, 27)
            (row,) = verifier.cases(old, new)
            self.assertEqual(row[2], "bfe_width")
            target = '"amdgpu6.00-amd-amdpal-unknown-gfx600"'
            asm = [
                f".amdgcn_target {target}\nf:\n"
                + "\n".join(ops)
                + f"\n.Lfunc_end0:\n.amd_amdgpu_isa {target}\n"
                for ops in row[3][:2]
            ]
            self.assertEqual(next(verifier.cases(old, new, lambda _: asm)), row)
            for outputs in (
                asm[::-1],
                [asm[0].replace("gfx600", "gfx601", 1), asm[1]],
                [asm[0], asm[1].split(".amd_amdgpu_isa")[0]],
                [asm[0], asm[1].replace("store_dword v0", "store_dword v1")],
            ):
                self.assertIsNone(next(verifier.cases(old, new, lambda _: outputs))[3])
            proofs[row[3][-1]] = f"case{i}"
            for bad in (
                new.replace("s3, 27", "s3, 26"),
                new.replace("i32 123", "i32 122"),
                new.replace("v0, s3", "v0, s2"),
                new.replace("s3, s3, 16", "s3, s3, 15"),
            ):
                self.assertIsNone(next(verifier.cases(old, bad))[3])
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(verifier, "prepare_model", return_value=ROOT),
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "MISMATCH", "case2": "MISMATCH"},
            )

    def test_mir_vote(self):
        run = ("# RUN: llc -mtriple=amdgpu8.03 -run-pass='amdgpu-reg-bank-select,"
               "amdgpu-reg-bank-legalize' %s -o - | FileCheck %s\n")
        entry = "---\nname: f\nlegalized: true\nbody: |\n  bb.0:\n    liveins: $sgpr0, $sgpr1\n"
        call = "G_INTRINSIC_CONVERGENT intrinsic(@llvm.amdgcn.wqm.vote)"
        text = run + entry + f"""    ; CHECK-LABEL: name: f
    ; CHECK: liveins: $sgpr0, $sgpr1
    ; CHECK-NEXT: {{{{  $}}}}
    ; CHECK-NEXT: [[X:%[0-9]+]]:sgpr(s32) = COPY $sgpr0
    ; CHECK-NEXT: [[C:%[0-9]+]]:sgpr(i32) = G_CONSTANT i32 1
    ; CHECK-NEXT: [[A:%[0-9]+]]:sgpr(i32) = G_AND [[X]], [[C]]
    ; CHECK-NEXT: [[V:%[0-9]+]]:vcc(s1) = G_AMDGPU_COPY_VCC_SCC [[A]](i32)
    ; CHECK-NEXT: [[W:%[0-9]+]]:vcc(s1) = {call}, [[V]](s1)
    %0:_(s32) = COPY $sgpr0
    %1:_(s1) = G_TRUNC %0
    %2:_(s1) = {call}, %1
...
"""
        out = '  target triple = "amdgpu8.03"\n' + entry + f"""    %0:sgpr(s32) = COPY $sgpr0
    %5:sgpr(i32) = G_CONSTANT i32 1
    %6:sgpr(i32) = G_AND %0, %5
    %7:vcc(s1) = G_AMDGPU_COPY_VCC_SCC %6(i32)
    %3:vcc(s1) = {call}, %7(s1)
...
"""
        def row(src, body):
            return next(verifier.mir_cases("", src, lambda line: [body]))[3]

        self.assertIsNone(row(text, out.replace("%6(i32)", "%5(i32)")))
        self.assertIsNone(row(text.replace("i32 1", "i32 2"), out.replace("i32 1", "i32 2")))
        self.assertIsNone(row(text.replace("G_TRUNC %0", "G_TRUNC %1"), out))
        src = ["%0:_(s32) = COPY $vgpr0", "%1:_(s32) = COPY $vgpr1",
               "%2:_(s1) = G_ICMP intpred(ne), %0, %1", f"%3:_(s1) = {call}, %2"]
        dst = ["%0:vgpr(s32) = COPY $vgpr0", "%1:vgpr(s32) = COPY $vgpr1",
               "%2:vcc(s1) = G_ICMP intpred(ne), %0(s32), %1", f"%3:vcc(s1) = {call}, %2(s1)"]
        live = ["bb.0:", "liveins: $vgpr0, $vgpr1"]
        vector = verifier.mir_vote(live, src, dst)
        with self.assertRaises(ValueError):
            verifier.mir_vote(live, src, [*dst[:2], dst[2].replace(", %1", ", %0"), dst[3]])
        with self.assertRaises(ValueError):
            verifier.mir_vote(live, src, [*dst[:-1], dst[-1].replace("%2(s1)", "%1(s1)")])
        dst[2] = dst[2].replace("(ne)", "(eq)")
        with self.assertRaises(ValueError):
            verifier.mir_vote(live, src, dst)

        live = ["bb.0:", "liveins: $sgpr0, $sgpr1"]
        src = [op.replace("vgpr", "sgpr") for op in src]
        dst = [
            "%0:sgpr(s32) = COPY $sgpr0", "%1:sgpr(s32) = COPY $sgpr1",
            "%2:sgpr(i32) = G_ICMP intpred(ne), %0(s32), %1",
            "%3:sgpr(i32) = G_CONSTANT i32 1",
            "%4:sgpr(i32) = G_AND %2, %3",
            "%5:vcc(s1) = G_AMDGPU_COPY_VCC_SCC %4(i32)",
            f"%6:vcc(s1) = {call}, %5(s1)",
        ]
        scalar = verifier.mir_vote(live, src, dst)
        for index, old, new in [(2, "ne", "eq"), (2, ", %1", ", %0"), (4, "%2", "%0")]:
            bad = dst.copy()
            bad[index] = bad[index].replace(old, new)
            with self.assertRaises(ValueError):
                verifier.mir_vote(live, src, bad)
        self.check_proofs([row(text, out)[-1], vector, scalar], [])

    def test_wqm_vote(self):
        text = """; RUN: llc -global-isel=0 -mtriple=amdgpu10.10 < %s | FileCheck %s
define amdgpu_ps float @f(i32 %v0, i32 %v1) #1 {
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %main_body
; CHECK-NEXT: v_cmp_eq_u32_e32 vcc_lo, v0, v1
; CHECK-NEXT: s_wqm_b32 s0, vcc_lo
; CHECK-NEXT: s_xor_b32 s0, s0, -1
; CHECK-NEXT: s_and_b32 s0, s0, exec_lo
; CHECK-NEXT: s_wqm_b32 s0, s0
; CHECK-NEXT: v_cndmask_b32_e64 v0, 0, 1.0, s0
; CHECK-NEXT: ; return to shader part epilog
main_body:
  %c = icmp eq i32 %v0, %v1
  %w1 = call i1 @llvm.amdgcn.wqm.vote(i1 %c)
  %n = xor i1 %w1, true
  %w2 = call i1 @llvm.amdgcn.wqm.vote(i1 %n)
  %r = select i1 %w2, float 1.0, float 0.0
  ret float %r
}
"""
        def row(src, asm=None):
            def output(line, *, head_only):
                self.assertTrue(head_only)
                return [asm]

            return next(verifier.cases("", src, output if asm else None))[3]

        target = verifier.ASSEMBLY_TARGETS["amdgpu10.10"]
        asm = checked_assembly(text, target)
        good = row(text, asm)[-1]
        self.assertIsNone(row(text, asm.replace("gfx1010", "gfx1100")))
        self.assertIsNone(row(text, asm.replace("vcc_lo", "s1")))
        self.assertIsNone(row(text.replace("v_cmp_eq_u32", "v_cmp_ne_u32")))
        self.assertIsNone(row(text.replace("vcc_lo, v0, v1", "vcc_lo, v0, v0")))
        self.assertIsNone(row(text.replace("s_and_b32 s0, s0, exec_lo", "s_mov_b32 s0, s0")))
        self.assertIsNone(row(text.replace("i1 %n)", "i1 %c)")))
        self.assertIsNone(row(text.replace("v0, 0, 1.0", "v0, 1.0, 0")))
        old = text.replace("-global-isel=0 ", "")
        with self.assertRaisesRegex(ValueError, "unmatched vote targets"):
            list(verifier.cases(old, text))
        split = text.replace("define ", text.splitlines()[0].replace("isel=0", "isel=1") + "\ndefine ")
        self.assertEqual([r[3][-1] for r in verifier.cases(old, split)], [good, good])
        scalar = """; RUN: llc -global-isel=1 -mtriple=amdgpu8.02 < %s | FileCheck %s
define amdgpu_ps float @f() #1 {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_wqm_b64 s[0:1], exec
; CHECK-NEXT: s_cselect_b32 s0, 1.0, 0
; CHECK-NEXT: v_mov_b32_e32 v0, s0
; CHECK-NEXT: ; return to shader part epilog
main_body:
  %w = call i1 @llvm.amdgcn.wqm.vote(i1 true)
  %r = select i1 %w, float 1.0, float 0.0
  ret float %r
}
"""
        self.assertIsNone(row(scalar.replace("], exec", "], vcc")))
        self.assertIsNone(row(scalar.replace("i1 true", "i1 false")))
        self.assertIsNone(row(scalar.replace("s0, 1.0, 0", "s0, 0, 1.0")))
        self.assertIsNone(row(scalar.replace("v0, s0", "v0, s1")))
        false = scalar.replace("s_wqm_b64 s[0:1], exec", "s_cmp_lg_u64 0, 0").replace(
            "i1 true", "i1 false"
        )
        self.check_proofs([good, row(scalar)[-1], row(false)[-1]], [])

    def test_wqm_vote_branch(self):
        direct = """; RUN: llc -global-isel=0 -mtriple=amdgpu10.10 < %s | FileCheck %s
define amdgpu_ps float @f(i32 %a, i32 %b, i32 %x) #1 {
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %entry
; CHECK-NEXT: v_cmp_eq_u32_e32 vcc_lo, 0, v2
; CHECK-NEXT: v_mov_b32_e32 v2, 0
; CHECK-NEXT: s_and_saveexec_b32 s0, vcc_lo
; CHECK-NEXT: ; %bb.1: ; %if
; CHECK-NEXT: v_cmp_eq_u32_e32 vcc_lo, v0, v1
; CHECK-NEXT: s_wqm_b32 s1, vcc_lo
; CHECK-NEXT: v_cndmask_b32_e64 v2, 2.0, 1.0, s1
; CHECK-NEXT: ; %bb.2: ; %end
; CHECK-NEXT: s_or_b32 exec_lo, exec_lo, s0
; CHECK-NEXT: v_mov_b32_e32 v0, v2
; CHECK-NEXT: ; return to shader part epilog
entry:
  %vote = icmp eq i32 %a, %b
  %cond = icmp eq i32 %x, 0
  br i1 %cond, label %if, label %end

if:
  %w = call i1 @llvm.amdgcn.wqm.vote(i1 %vote)
  %f = select i1 %w, float 1.0, float 2.0
  br label %end

end:
  %r = phi float [ %f, %if ], [ 0.0, %entry ]
  ret float %r
}
"""
        inverted = """; RUN: llc -global-isel=1 -mtriple=amdgpu8.02 < %s | FileCheck %s
define amdgpu_ps float @f(i32 %x, float %y) #1 {
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %entry
; CHECK-NEXT: v_cmp_eq_u32_e32 vcc, 0, v0
; CHECK-NEXT: s_mov_b64 s[2:3], exec
; CHECK-NEXT: v_cndmask_b32_e64 v0, 1.0, 0, vcc
; CHECK-NEXT: s_and_saveexec_b64 s[0:1], vcc
; CHECK-NEXT: ; %bb.1: ; %if
; CHECK-NEXT: s_xor_b64 s[2:3], vcc, s[2:3]
; CHECK-NEXT: s_and_b64 s[2:3], s[2:3], exec
; CHECK-NEXT: s_wqm_b64 s[2:3], s[2:3]
; CHECK-NEXT: v_cndmask_b32_e64 v0, 2.0, 1.0, s[2:3]
; CHECK-NEXT: ; %bb.2: ; %end
; CHECK-NEXT: s_or_b64 exec, exec, s[0:1]
; CHECK-NEXT: v_mul_f32_e32 v0, v0, v1
; CHECK-NEXT: ; return to shader part epilog
entry:
  %cond = icmp eq i32 %x, 0
  %not.cond = xor i1 %cond, true
  %not.cond.f = uitofp i1 %not.cond to float
  br i1 %cond, label %if, label %end

if:
  %w = call i1 @llvm.amdgcn.wqm.vote(i1 %not.cond)
  %f = select i1 %w, float 1.0, float 2.0
  br label %end

end:
  %p = phi float [ %f, %if ], [ %not.cond.f, %entry ]
  %r = fmul float %p, %y
  ret float %r
}
"""
        def row(text):
            return next(verifier.cases("", text))[3]

        self.assertIsNone(row(direct.replace("s_or_b32 exec_lo, exec_lo, s0", "s_or_b32 exec_lo, exec_lo, s1")))
        self.assertIsNone(row(direct.replace("[ 0.0, %entry ]", "[ 1.0, %entry ]")))
        self.assertIsNone(row(direct.replace("vcc_lo, 0, v2", "vcc_lo, 0, v1")))
        self.assertIsNone(row(direct.replace("v2, 2.0, 1.0", "v0, 2.0, 1.0")))
        self.assertIsNone(row(inverted.replace("s[2:3], s[2:3], exec", "s[2:3], s[2:3], vcc")))
        self.assertIsNone(row(inverted.replace("vote(i1 %not.cond)", "vote(i1 %cond)")))
        self.assertIsNone(row(inverted.replace("v0, 1.0, 0,", "v0, 0, 1.0,")))
        self.assertIsNone(row(direct.replace("v_mov_b32_e32 v2, 0", "v_mov_b32_e32 v2, 1")))
        direct_pair = row(direct)[-1]
        wrong_init = direct_pair[-1].replace("init : BitVec 32 := 0", "init : BitVec 32 := 1")
        self.check_proofs([direct_pair, row(inverted)[-1]], [(*direct_pair[:-1], wrong_init)])

    def test_wqm_vote_both(self):
        text = """; RUN: llc -global-isel=0 -mtriple=amdgpu11.00 < %s | FileCheck %s
define amdgpu_ps float @f(i32 %a, i32 %b, i32 %x, float %y) #1 {
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %entry
; CHECK-NEXT: v_cmp_ne_u32_e64 s0, 0, v2
; CHECK-NEXT: v_cmp_eq_u32_e32 vcc_lo, v0, v1
; CHECK-NEXT: ; implicit-def: $vgpr0
; CHECK-NEXT: s_and_saveexec_b32 s1, s0
; CHECK-NEXT: s_delay_alu instid0(SALU_CYCLE_1)
; CHECK-NEXT: s_xor_b32 s0, exec_lo, s1
; CHECK-NEXT: ; %bb.1: ; %else
; CHECK-NEXT: s_and_b32 s1, vcc_lo, exec_lo
; CHECK-NEXT: s_delay_alu instid0(SALU_CYCLE_1) | instskip(NEXT) | instid1(SALU_CYCLE_1)
; CHECK-NEXT: s_wqm_b32 s1, s1
; CHECK-NEXT: v_cndmask_b32_e64 v0, 4.0, 0x40400000, s1
; CHECK-NEXT: ; %bb.2: ; %Flow
; CHECK-NEXT: s_and_not1_saveexec_b32 s0, s0
; CHECK-NEXT: ; %bb.3: ; %then
; CHECK-NEXT: s_and_b32 s1, vcc_lo, exec_lo
; CHECK-NEXT: s_delay_alu instid0(SALU_CYCLE_1) | instskip(NEXT) | instid1(SALU_CYCLE_1)
; CHECK-NEXT: s_wqm_b32 s1, s1
; CHECK-NEXT: v_cndmask_b32_e64 v0, 2.0, 1.0, s1
; CHECK-NEXT: ; %bb.4: ; %end
; CHECK-NEXT: s_or_b32 exec_lo, exec_lo, s0
; CHECK-NEXT: s_delay_alu instid0(VALU_DEP_1)
; CHECK-NEXT: v_mul_f32_e32 v0, v0, v3
; CHECK-NEXT: s_waitcnt_depctr depctr_va_vdst(0)
; CHECK-NEXT: ; return to shader part epilog
entry:
  %vote = icmp eq i32 %a, %b
  %cond = icmp eq i32 %x, 0
  br i1 %cond, label %then, label %else

then:
  %w1 = call i1 @llvm.amdgcn.wqm.vote(i1 %vote)
  %f1 = select i1 %w1, float 1.0, float 2.0
  br label %end

else:
  %w2 = call i1 @llvm.amdgcn.wqm.vote(i1 %vote)
  %f2 = select i1 %w2, float 3.0, float 4.0
  br label %end

end:
  %p = phi float [ %f1, %then ], [ %f2, %else ]
  %r = fmul float %p, %y
  ret float %r
}
"""
        def row(src):
            return next(verifier.cases("", src))[3]

        mask = "; CHECK-NEXT: s_and_b32 s1, vcc_lo, exec_lo"
        for pos in (text.index(mask), text.rindex(mask)):
            self.assertIsNone(row(text[:pos] + text[pos:].replace(mask, mask.replace("exec_lo", "s0"), 1)))
        self.assertIsNone(row(text.replace("s_and_not1_saveexec", "s_and_saveexec")))
        self.assertIsNone(row(text.replace("v_cmp_ne_u32_e64", "v_cmp_eq_u32_e64")))
        self.assertIsNone(row(text.replace("4.0, 0x40400000", "4.0, 2.0")))
        self.assertIsNone(row(text.replace("%f2, %else", "%f1, %else")))
        self.assertIsNone(row(text.replace("v0, 2.0, 1.0", "v0, 1.0, 2.0")))
        self.assertIsNone(row(text.replace("v_mul_f32_e32 v0, v0,", "v_mul_f32_e32 v0, v1,")))
        self.check_proofs([row(text)[-1]], [])

    def test_atomic_vote(self):
        text = """; RUN: llc -mtriple=amdgpu6.00-- - -amdgpu-atomic-optimizer-strategy=DPP < %s | FileCheck %s
define amdgpu_ps void @add_i32_varying(ptr addrspace(8) inreg %out, ptr addrspace(8) inreg %inout, i32 %val) {
; CHECK-LABEL: add_i32_varying:
; CHECK: ; %bb.0: ; %entry
; CHECK-NEXT: buffer_atomic_add v0, off, s[4:7], 0 glc
; CHECK-NEXT: s_wqm_b64 s[4:5], exec
; CHECK-NEXT: s_and_b64 s[4:5], s[4:5], exec
; CHECK-NEXT: s_cbranch_scc0 .LBB1_2
; CHECK-NEXT: s_waitcnt vmcnt(0)
; CHECK-NEXT: buffer_store_dword v0, off, s[0:3], 0
; CHECK-NEXT: .LBB1_2:
; CHECK-NEXT: s_endpgm
entry:
  %cond1 = call i1 @llvm.amdgcn.wqm.vote(i1 true)
  %old = call i32 @llvm.amdgcn.raw.ptr.buffer.atomic.add(i32 %val, ptr addrspace(8) %inout, i32 0, i32 0, i32 0)
  %cond2 = call i1 @llvm.amdgcn.wqm.vote(i1 true)
  %cond = and i1 %cond1, %cond2
  br i1 %cond, label %if, label %else
if:
  %bitcast = bitcast i32 %old to float
  call void @llvm.amdgcn.raw.ptr.buffer.store.f32(float %bitcast, ptr addrspace(8) %out, i32 0, i32 0, i32 0)
  ret void
else:
  ret void
}
"""
        def row(src, asm=None):
            output = (lambda line, *, head_only: [asm]) if asm else None
            return next(verifier.cases("", src, output))[3]

        asm = checked_assembly(text, verifier.ASSEMBLY_TARGETS["amdgpu6.00"]).replace("\nf:", "\nadd_i32_varying:")
        self.assertIsNone(row(text, asm.replace("s_cbranch_scc0", "s_cbranch_scc1")))
        self.assertIsNone(row(text.replace("; CHECK-NEXT: s_waitcnt vmcnt(0)\n", "")))
        self.assertIsNone(row(text.replace("i1 true", "i1 false", 1)))
        self.assertIsNone(row(text.replace("buffer_atomic_add v0", "buffer_atomic_add v1")))
        self.assertIsNone(row(text.replace("buffer_store_dword v0", "buffer_store_dword v1")))
        self.assertIsNone(row(text.replace("s_and_b64", "v_readfirstlane_b32 s4, v0\n; CHECK-NEXT: s_and_b64")))
        self.assertIsNone(row(text.replace("s_cbranch", "s_bcnt1_i32_b64 s14, s[14:15]\n; CHECK-NEXT: s_cbranch")))

        ops = """s_mov_b32 s8, exec_lo
s_mov_b32 s10, s8
s_wqm_b32 s8, exec_lo
s_and_saveexec_b32 s9, s10
s_cbranch_execz .LBB1_4
s_or_saveexec_b32 s10, -1
v_cndmask_b32_e64 v1, 0, v0, s10
v_mov_b32_e32 v3, 0
v_add_nc_u32_dpp v1, v1, v1 row_shr:1 row_mask:0xf bank_mask:0xf bound_ctrl:1
v_add_nc_u32_dpp v1, v1, v1 row_shr:2 row_mask:0xf bank_mask:0xf bound_ctrl:1
v_add_nc_u32_dpp v1, v1, v1 row_shr:4 row_mask:0xf bank_mask:0xf bound_ctrl:1
v_add_nc_u32_dpp v1, v1, v1 row_shr:8 row_mask:0xf bank_mask:0xf bound_ctrl:1
v_permlanex16_b32 v2, v1, -1, -1
v_add_nc_u32_dpp v1, v2, v1 quad_perm:[0,1,2,3] row_mask:0xa bank_mask:0xf
v_readlane_b32 s12, v1, 31
v_mov_b32_dpp v3, v1 row_shr:1 row_mask:0xf bank_mask:0xf
v_readlane_b32 s11, v1, 15
s_mov_b32 exec_lo, s10
v_mbcnt_lo_u32_b32 v0, exec_lo, 0
s_or_saveexec_b32 s10, -1
v_writelane_b32 v3, s11, 16
s_mov_b32 exec_lo, s10
v_cmp_eq_u32_e32 vcc_lo, 0, v0
s_and_saveexec_b32 s10, vcc_lo
s_cbranch_execz .LBB1_3
v_mov_b32_e32 v0, s12
buffer_atomic_add v0, off, s[4:7], 0 glc
.LBB1_3:
s_waitcnt_depctr depctr_vm_vsrc(0)
s_or_b32 exec_lo, exec_lo, s10
s_waitcnt vmcnt(0)
v_readfirstlane_b32 s4, v0
v_mov_b32_e32 v0, v3
v_add_nc_u32_e32 v4, s4, v0
.LBB1_4:
s_or_b32 exec_lo, exec_lo, s9
s_wqm_b32 s4, exec_lo
s_and_b32 s4, s8, s4
s_and_b32 s4, s4, exec_lo
s_cbranch_scc0 .LBB1_6
buffer_store_dword v4, off, s[0:3], 0
.LBB1_6:
s_endpgm"""
        for old, new in [
            ("v_cmp_eq_u32_e32 vcc_lo, 0, v0", "v_cmp_eq_u32_e32 vcc_lo, 1, v0"),
            ("s_and_saveexec_b32 s10, vcc_lo", "s_and_saveexec_b32 s10, s8"),
            ("s_or_saveexec_b32 s10, -1", "s_or_saveexec_b32 s10, 1"),
            ("v1, 0, v0, s10", "v1, 0, v0, s8"),
            ("v1, 0, v0, s10", "v1, v0, 0, s10"),
            ("v_add_nc_u32_e32 v4, s4, v0", "v_add_nc_u32_e32 v4, s4, v1"),
            ("s_waitcnt vmcnt(0)", "s_waitcnt vmcnt(1)"),
            ("s_waitcnt_depctr depctr_vm_vsrc(0)", ""),
            ("row_shr:8", "row_shr:4"),
            ("bound_ctrl:1", "bound_ctrl:0"),
            ("bank_mask:0xf", "bank_mask:0x7"),
            ("row_mask:0xa", "row_mask:0xc"),
            ("v_permlanex16_b32", "v_permlane16_b32"),
            ("v2, v1, -1, -1", "v2, v1, -1, 0"),
            ("quad_perm:[0,1,2,3]", "quad_perm:[1,0,2,3]"),
            ("s12, v1, 31", "s12, v1, 15"),
            ("v3, v1 row_shr:1", "v3, v1 row_shr:2"),
            ("v_mov_b32_e32 v3, 0", "v_mov_b32_e32 v3, 1"),
            ("s11, v1, 15", "s11, v1, 14"),
            ("v3, s11, 16", "v3, s11, 17"),
            ("store_dword v4", "store_dword v3"),
            ("s_mov_b32 exec_lo, s10", "s_mov_b32 exec_lo, s8"),
            ("s4, s8, s4", "s4, s9, s4"),
            ("s_cbranch_execz .LBB1_3", "s_cbranch_execz .LBB1_4"),
            ("s4, v0", "s8, v0"),
            ("v_readfirstlane_b32 s4, v0", "v_readlane_b32 s4, v0, 0"),
        ]:
            with self.assertRaises(ValueError):
                verifier.atomic_vote_masks(ops.replace(old, new).splitlines(), 32, True, 10)
        pair = verifier.atomic_vote_masks(ops.splitlines(), 32, True, 10)
        self.check_proofs(
            [pair, row(text, asm)[-1], ("wqm_scan", 64, True), ("wqm_scan", 64, False)], []
        )

    def test_constant_atomic_vote(self):
        ops = """s_mov_b64 s[12:13], exec
s_wqm_b64 s[8:9], exec
s_and_saveexec_b64 s[10:11], s[12:13]
s_cbranch_execz .LBB0_4
v_mbcnt_lo_u32_b32 v0, exec_lo, 0
s_mov_b64 s[14:15], exec
s_mov_b64 s[12:13], exec
v_mbcnt_hi_u32_b32 v0, exec_hi, v0
v_cmpx_eq_u32_e32 0, v0
s_cbranch_execz .LBB0_3
s_bcnt1_i32_b64 s14, s[14:15]
s_mul_i32 s14, s14, 5
v_mov_b32_e32 v1, s14
buffer_atomic_add_u32 v1, off, s[4:7], null th:TH_ATOMIC_RETURN
.LBB0_3:
s_or_b64 exec, exec, s[12:13]
s_wait_loadcnt 0x0
v_readfirstlane_b32 s4, v1
v_mad_u32_u24 v0, 5, v0, s4
.LBB0_4:
s_or_b64 exec, exec, s[10:11]
s_wqm_b64 s[4:5], exec
s_and_b64 s[4:5], s[8:9], s[4:5]
s_and_b64 s[4:5], s[4:5], exec
s_cbranch_scc0 .LBB0_6
buffer_store_b32 v0, off, s[0:3], null
.LBB0_6:
s_endpgm"""
        for old, new in [
            ("s_wait_loadcnt 0x0", "s_waitcnt vmcnt(0)"),
            ("s_wait_loadcnt 0x0\nv_readfirstlane_b32 s4, v1", "v_readfirstlane_b32 s4, v1\ns_wait_loadcnt 0x0"),
            ("exec_hi, v0", "exec_lo, v0"),
            ("v_cmpx_eq_u32_e32", "v_cmpx_ne_u32_e32"),
            ("s_cbranch_execz .LBB0_3", "s_cbranch_execnz .LBB0_3"),
            ("s_or_b64 exec, exec, s[12:13]", "s_or_b64 exec, exec, s[14:15]"),
            ("s14, s[14:15]", "s14, exec"),
            ("s14, s14, 5", "s14, s14, 6"),
            ("s4, v1", "s4, v0"),
            ("5, v0, s4", "5, v1, s4"),
            ("store_b32 v0", "store_b32 v1"),
        ]:
            with self.subTest(old=old), self.assertRaises(ValueError):
                verifier.atomic_vote_masks(ops.replace(old, new).splitlines(), 64, False, 13)
        pair = verifier.atomic_vote_masks(ops.splitlines(), 64, False, 13)
        self.check_proofs([pair, ("wqm_constant", 32)], [])

    def test_vote_phi_kill(self):
        ir = """define amdgpu_ps float @f(float %a, i32 %b, float %c) {
entry:
%.1 = fptosi float %a to i32
%.2 = or i32 %b, %.1
%.3 = and i32 %.2, 1
%.not = icmp eq i32 %.3, 0
br i1 %.not, label %endif1, label %if1
if1:
br i1 false, label %if3, label %endif1
if3:
br label %endif1
endif1:
%.0 = phi i1 [ false, %if3 ], [ false, %if1 ], [ true, %entry ]
%.4 = call i1 @llvm.amdgcn.wqm.vote(i1 %.0)
call void @llvm.amdgcn.kill(i1 %.4)
%.test0 = fadd nsz arcp float %c, 1.0
%.test1 = fptosi float %.test0 to i32
br i1 %.0, label %if2, label %endif2
if2:
%.5 = getelementptr inbounds ptr addrspace(8), ptr addrspace(6) poison, i32 31, !amdgpu.uniform !0
%.6 = load ptr addrspace(8), ptr addrspace(6) %.5, align 16, !invariant.load !0
%.7 = call i32 @llvm.amdgcn.raw.ptr.buffer.atomic.swap.i32(i32 %.test1, ptr addrspace(8) %.6, i32 4, i32 0, i32 0)
%.8 = sitofp i32 %.7 to float
br label %endif2
endif2:
%.9 = phi float [ %.8, %if2 ], [ 0.0, %endif1 ]
ret float %.9
}"""
        ops = """v_cvt_i32_f32_e32 v0, v0
s_mov_b64 s[0:1], exec
s_mov_b64 s[2:3], -1
v_or_b32_e32 v0, v1, v0
v_and_b32_e32 v0, 1, v0
v_cmp_eq_u32_e32 vcc, 1, v0
s_and_saveexec_b64 s[4:5], vcc
; %bb.1: ; %if1
s_xor_b64 s[2:3], exec, -1
; %bb.2: ; %endif1
s_or_b64 exec, exec, s[4:5]
s_and_b64 s[4:5], s[2:3], exec
s_wqm_b64 s[4:5], s[4:5]
s_andn2_b64 s[4:5], exec, s[4:5]
s_andn2_b64 s[0:1], s[0:1], s[4:5]
s_cbranch_scc0 .LBB0_6
; %bb.3: ; %endif1
s_and_b64 exec, exec, s[0:1]
v_mov_b32_e32 v0, 0
s_and_saveexec_b64 s[0:1], s[2:3]
s_cbranch_execz .LBB0_5
; %bb.4: ; %if2
s_mov_b32 s3, 0
s_load_dwordx2 s[4:5], s[2:3], 0x0
v_add_f32_e32 v0, 1.0, v2
v_cvt_i32_f32_e32 v0, v0
s_waitcnt lgkmcnt(0)
s_mov_b32 s6, s4
s_mov_b32 s7, s5
buffer_atomic_swap v0, off, s[4:7], 0 offset:4 glc
s_waitcnt vmcnt(0) expcnt(0)
v_cvt_f32_i32_e32 v0, v0
.LBB0_5: ; %endif2
s_or_b64 exec, exec, s[0:1]
s_branch .LBB0_7
.LBB0_6:
s_mov_b64 exec, 0
exp null, off, off, off, off done vm
s_endpgm
.LBB0_7:
; return to shader part epilog"""
        def row(src, code):
            checks = "; SI-LABEL: f:\n; SI: ; %bb.0: ; %entry\n"
            checks += "".join(f"; SI-NEXT: {op}\n" for op in code.splitlines())
            text = "; RUN: llc < %s -mtriple=amdgpu6.01 | FileCheck --check-prefix=SI %s\n"
            text += src.replace("entry:", checks + "entry:")
            return next(verifier.cases("", text))[3]

        self.assertIsNone(row(ir.replace("true, %entry", "false, %entry"), ops))
        self.assertIsNone(row(ir.replace("icmp eq i32 %.3, 0", "icmp eq i32 %.3, 1"), ops))
        self.assertIsNone(row(ir, ops.replace("v_or_b32_e32 v0, v1", "v_or_b32_e32 v0, v2")))
        self.assertIsNone(row(ir, ops.replace("vcc, 1, v0", "vcc, 0, v0")))
        self.assertIsNone(row(ir, ops.replace("s[4:5], s[2:3], exec", "s[4:5], s[2:3], -1")))
        self.assertIsNone(row(ir, ops.replace("s_cbranch_scc0", "s_cbranch_scc1")))
        short = ir.split("%.test0 =")[0] + "ret float 0.0\n}"
        direct = ops[:ops.index("s_and_saveexec_b64 s[0:1]")] + ops[ops.index("s_branch .LBB0_7"):]
        self.assertEqual(row(short, direct)[-1], row(ir, ops)[-1])
        self.assertIsNone(row(short, ops))
        self.assertIsNone(row(ir.replace("br i1 %.0,", "br i1 %.4,"), ops))
        self.assertIsNone(row(ir, ops.replace("s[0:1], s[2:3]", "s[0:1], s[4:5]")))
        self.assertIsNone(row(ir, ops.replace("execz .LBB0_5", "execz .LBB0_7")))
        self.assertIsNone(row(ir, ops.replace("exec, exec, s[0:1]", "exec, exec, s[2:3]")))
        self.check_proofs([row(ir, ops)[-1]], [])

    def test_wqm_vote_kill(self):
        text = """; RUN: llc -global-isel=0 -mtriple=amdgpu11.00 < %s | FileCheck %s
define amdgpu_ps float @f(i32 %v0, i32 %v1) #1 {
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %main_body
; CHECK-NEXT: v_cmp_eq_u32_e32 vcc_lo, v0, v1
; CHECK-NEXT: s_mov_b32 s0, exec_lo
; CHECK-NEXT: s_wqm_b32 s1, vcc_lo
; CHECK-NEXT: s_delay_alu instid0(SALU_CYCLE_1) | instskip(NEXT) | instid1(SALU_CYCLE_1)
; CHECK-NEXT: s_and_not1_b32 s1, exec_lo, s1
; CHECK-NEXT: s_and_not1_b32 s0, s0, s1
; CHECK-NEXT: s_cbranch_scc0 .LBB3_2
; CHECK-NEXT: ; %bb.1: ; %main_body
; CHECK-NEXT: s_and_b32 exec_lo, exec_lo, s0
; CHECK-NEXT: v_mov_b32_e32 v0, 0
; CHECK-NEXT: s_branch .LBB3_3
; CHECK-NEXT: .LBB3_2:
; CHECK-NEXT: s_mov_b32 exec_lo, 0
; CHECK-NEXT: exp mrt0, off, off, off, off done
; CHECK-NEXT: s_endpgm
; CHECK-NEXT: .LBB3_3:
; CHECK-NEXT: s_waitcnt_depctr depctr_va_vdst(0)
; CHECK-NEXT: ; return to shader part epilog
main_body:
  %c = icmp eq i32 %v0, %v1
  %w = call i1 @llvm.amdgcn.wqm.vote(i1 %c)
  call void @llvm.amdgcn.kill(i1 %w)
  ret float 0.0
}
"""
        def row(src, asm=None):
            output = (lambda line, *, head_only: [asm]) if asm else None
            return next(verifier.cases("", src, output))[3]

        asm = checked_assembly(text, verifier.ASSEMBLY_TARGETS["amdgpu11.00"])
        self.assertIsNone(row(text, asm.replace("s_waitcnt_depctr depctr_va_vdst(0)", "")))
        self.assertIsNone(row(text.replace("s_cbranch_scc0", "s_cbranch_scc1")))
        self.assertIsNone(row(text.replace("s_branch .LBB3_3", "s_branch .LBB3_2")))
        self.assertIsNone(row(text.replace("s0, s0, s1", "s0, s1, s0")))
        self.assertIsNone(row(text.replace("kill(i1 %w)", "kill(i1 %c)")))
        self.assertIsNone(row(text.replace("v_mov_b32_e32 v0, 0", "v_mov_b32_e32 v0, 1")))
        self.assertIsNone(row(text.replace("ret float 0.0", "ret float 1.0")))
        self.check_proofs([row(text, asm)[-1], ("wqm_kill", 64)], [])

    def test_ballot(self):
        ir = """define amdgpu_cs i32 @f(i32 %x, i32 inreg %y) {
%a = icmp ult i32 %x, 12
%b = icmp ult i32 %y, 34
%c = xor i1 %a, %b
%m = call i32 @llvm.amdgcn.ballot.i32(i1 %c)
%test = icmp ne i32 %m, 0
br i1 %test, label %yes, label %no
yes:
ret i32 42
no:
ret i32 33
}""".splitlines()
        ops = [
            "v_cmp_gt_u32_e32 vcc_lo, 12, v0",
            "s_cmp_lt_u32 s0, 34",
            "s_cselect_b32 s0, -1, 0",
            "s_xor_b32 s0, vcc_lo, s0",
            "s_and_b32 vcc_lo, exec_lo, s0",
            "s_cbranch_vccz .LBB1_2",
            "s_mov_b32 s0, 42",
            "s_branch .LBB1_3",
            ".LBB1_2:",
            "s_mov_b32 s0, 33",
            "s_branch .LBB1_3",
            ".LBB1_3:",
        ]
        pair = verifier.ballot(ir, ops)[-1]
        self.assertIn("activeMask", pair[2])
        self.check_proofs([pair], [(32, pair[1], "(xorB (activeMask v0 v1) s0).1")])
        for index, bad in [(4, "s_mov_b32 vcc_lo, s0"), (5, "s_cbranch_vccz .LBB1_3")]:
            with self.assertRaises(ValueError):
                verifier.ballot(ir, ops[:index] + [bad] + ops[index + 1 :])

    def test_local_proofs(self):
        mul = """define i32 @f(i32 %x, i32 %y) {
  %m = call i32 @llvm.amdgcn.mulhi.i24(i32 %x, i32 %y)
  %l = shl i32 %m, 16
  %h = ashr i32 %l, 16
  ret i32 %h
}"""
        buf = """define amdgpu_ps i32 @f(<4 x i32> inreg %d, i32 inreg %i) {
%base = shl i32 %i, 8
%off = add nuw i32 %base, 32772
%r = call i32 @llvm.amdgcn.s.buffer.load.i32(<4 x i32> %d, i32 %off, i32 0)
ret i32 %r
}"""
        load = [
            "s_lshl_b32 s4, s4, 8",
            "s_buffer_load_b32 s0, s[0:3], s4 offset:0x8004",
        ]
        mode = "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 2, 2), "
        fma = """define float @f(float %a, float %b, float %c) {
%m = call contract float @llvm.amdgcn.fmul.legacy(float %a, float %b)
%r = fsub contract float %m, %c
ret float %r
}"""
        ops = ["v_fma_legacy_f32 v0, v0, v1, -v2", "s_setpc_b64 s[30:31]"]
        with self.assertRaises(ValueError):
            verifier.contracted_fma(
                fma.replace("call contract", "call").splitlines(), ops
            )
        bf = """define <4 x bfloat> @f(<4 x float> %a) {
%r = fptrunc <4 x float> %a to <4 x bfloat>
ret <4 x bfloat> %r
}""".splitlines()
        pack = ["v_cvt_pk_bf16_f32 v0, v0, v1", "v_cvt_pk_bf16_f32 v1, v2, v3", ops[-1]]
        good = [
            verifier.added(mul, ["v_mul_hi_i32_i24_e32 v0, v0, v1"]),
            verifier.buffer_offsets(buf.splitlines(), load),
            verifier.mode_change([], [mode + "0"], []),
            verifier.contracted_fma(fma.splitlines(), ops),
            verifier.packed_bfloat(bf, pack),
        ]
        bad = [
            verifier.added(mul, ["v_mul_hi_u32_u24_e32 v0, v0, v1"]),
            verifier.buffer_offsets(buf.replace(" nuw", "").splitlines(), load),
            verifier.mode_change([], [mode + "1"], []),
            verifier.contracted_fma(
                fma.splitlines(), [ops[0].replace("-v2", "v2"), ops[1]]
            ),
            verifier.packed_bfloat(
                bf, [pack[0].replace("v0, v1", "v1, v0")] + pack[1:]
            ),
        ]
        self.check_proofs([r[-1] for r in good], [r[-1] for r in bad])

    def check_proofs(self, good, bad):
        proofs = {pair: f"case{i}" for i, pair in enumerate(good + bad)}
        self.assertEqual(len(proofs), len(good + bad))
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(
            StringIO()
        ), patch.object(
            verifier,
            "prepare_model",
            return_value=ROOT,
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {f"case{i}": "PROVED" for i in range(len(good))},
            )

    def test_bit_select(self):
        vector = """; RUN: llc -mtriple=amdgpu11.00-amd-amdhsa < %s | FileCheck %s
define <2 x i32> @f(<2 x i32> %g, <2 x i32> %v) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)
; CHECK-NEXT: v_bfe_i32 v0, v0, 4, 1
; CHECK-NEXT: v_bfe_i32 v1, v1, 31, 1
; CHECK-NEXT: v_and_b32_e32 v0, v0, v2
; CHECK-NEXT: v_and_b32_e32 v1, v1, v3
; CHECK-NEXT: s_setpc_b64 s[30:31]
  %and = and <2 x i32> %g, <i32 16, i32 -2147483648>
  %cmp = icmp eq <2 x i32> %and, zeroinitializer
  %sel = select <2 x i1> %cmp, <2 x i32> zeroinitializer, <2 x i32> %v
  ret <2 x i32> %sel
}
"""
        splat = """; RUN: llc -mtriple=amdgpu9.42-amd-amdhsa < %s | FileCheck %s
define i32 @f(i32 %g, <2 x i32> %v) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)
; CHECK-NEXT: v_bfe_i32 v3, v0, 3, 1
; CHECK-NEXT: v_bfe_i32 v0, v0, 30, 1
; CHECK-NEXT: v_and_b32_e32 v2, v3, v2
; CHECK-NEXT: v_and_b32_e32 v0, v0, v1
; CHECK-NEXT: v_xor_b32_e32 v0, v0, v2
; CHECK-NEXT: s_setpc_b64 s[30:31]
  %ins = insertelement <2 x i32> poison, i32 %g, i64 0
  %splat = shufflevector <2 x i32> %ins, <2 x i32> poison, <2 x i32> zeroinitializer
  %and = and <2 x i32> %splat, <i32 1073741824, i32 8>
  %cmp = icmp ne <2 x i32> %and, zeroinitializer
  %sel = select <2 x i1> %cmp, <2 x i32> %v, <2 x i32> zeroinitializer
  %e0 = extractelement <2 x i32> %sel, i64 0
  %e1 = extractelement <2 x i32> %sel, i64 1
  %xor = xor i32 %e0, %e1
  ret i32 %xor
}
"""
        def check(text, asm=None):
            old = text.replace("v_bfe_i32", "v_bfe_u32")
            output = (lambda line, *, head_only: [asm]) if asm else None
            row, = verifier.cases(old, text, output)
            self.assertEqual(row[2], "bit_select")
            return row[3]

        asm = checked_assembly(vector, "amdgpu11.00-amd-amdhsa-unknown-gfx1100")
        asm = asm.replace(".amd_amdgpu_isa", ".amdgcn_target")
        self.assertIsNone(check(vector, asm.replace("31, 1", "30, 1")))
        self.assertIsNone(check(vector.replace("i32 16,", "i32 17,")))
        self.assertIsNone(check(splat.replace("icmp ne", "icmp eq")))
        self.assertIsNone(check(splat.replace("%sel, i64 1", "%sel, i64 0")))
        self.check_proofs(
            [check(vector, asm)[-1], check(splat)[-1]],
            [check(vector.replace("v1, v1, v3", "v1, v1, v2"))[-1],
             check(splat.replace("30, 1", "29, 1"))[-1]],
        )

    def test_scalar_bit_select(self):
        text = """; RUN: llc -mtriple=amdgpu11.00-amd-amdhsa < %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(1) %out, i32 %g, <2 x i32> %v) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_clause 0x2
; CHECK-NEXT: s_load_b32 s6, s[4:5], 0x8
; CHECK-NEXT: s_load_b64 s[0:1], s[4:5], 0x10
; CHECK-NEXT: s_load_b64 s[2:3], s[4:5], 0x0
; CHECK-NEXT: s_waitcnt lgkmcnt(0)
; CHECK-NEXT: s_bfe_i32 s4, s6, 0x10001
; CHECK-NEXT: s_bfe_i32 s5, s6, 0x10000
; CHECK-NEXT: s_and_b32 s1, s4, s1
; CHECK-NEXT: s_and_b32 s0, s5, s0
; CHECK-NEXT: s_xor_b32 s0, s0, s1
; CHECK-NEXT: v_dual_mov_b32 v0, 0 :: v_dual_mov_b32 v1, s0
; CHECK-NEXT: global_store_b32 v0, v1, s[2:3]
; CHECK-NEXT: s_endpgm
  %ins = insertelement <2 x i32> poison, i32 %g, i64 0
  %splat = shufflevector <2 x i32> %ins, <2 x i32> poison, <2 x i32> zeroinitializer
  %and = and <2 x i32> %splat, <i32 1, i32 2>
  %cmp = icmp eq <2 x i32> %and, zeroinitializer
  %sel = select <2 x i1> %cmp, <2 x i32> zeroinitializer, <2 x i32> %v
  %e0 = extractelement <2 x i32> %sel, i64 0
  %e1 = extractelement <2 x i32> %sel, i64 1
  %xor = xor i32 %e0, %e1
  store i32 %xor, ptr addrspace(1) %out
  ret void
}
"""
        def check(src):
            row, = verifier.cases("", src)
            self.assertEqual(row[2], "scalar_bit_select")
            return row[3]

        for old, new in (
            ("0x8", "0xc"), ("lgkmcnt(0)", "lgkmcnt(1)"),
            ("v1, s0", "v1, s1"), ("v1, s[2:3]", "v1, s[6:7]"),
            ("s4, s6", "s2, s6"), ("store i32 %xor", "store i32 %e1"),
        ):
            self.assertIsNone(check(text.replace(old, new)))
        self.check_proofs(
            [check(text)[-1]],
            [check(text.replace("0x10001", "0x20001"))[-1]],
        )

    def select_loop_fixture(self):
        return """; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_kernel void @f(i1 %c, <4 x i32> %a, <4 x i32> %b) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1
; CHECK-NEXT: s_mov_b64 s[64:65], 0
; CHECK-NEXT: v_nop
; CHECK-NEXT: global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
; CHECK-NEXT: s_load_b128 s[0:3], s[4:5], 0x24 nv
; CHECK-NEXT: s_mov_b32 s6, 0
; CHECK-NEXT: s_wait_xcnt 0x0
; CHECK-NEXT: s_mov_b32 s5, 16
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: s_mov_b32 s7, s2
; CHECK-NEXT: .LBB0_1: ; %loop
; CHECK-NEXT: ; =>This Inner Loop Header: Depth=1
; CHECK-NEXT: s_cmp_eq_u32 s6, 7
; CHECK-NEXT: s_cselect_b32 s4, s0, s1
; CHECK-NEXT: ;;#ASMSTART
; CHECK-NEXT: ; use s[4:7]
; CHECK-NEXT: ;;#ASMEND
; CHECK-NEXT: s_add_co_i32 s6, s6, 1
; CHECK-NEXT: s_cmp_lt_u32 s6, s3
; CHECK-NEXT: s_cbranch_scc1 .LBB0_1
; CHECK-NEXT: ; %bb.2: ; %exit
; CHECK-NEXT: s_endpgm
  %s = select i1 %c, <4 x i32> %a, <4 x i32> %b
  call void asm sideeffect "; use $0", "s"(<4 x i32> %s)
  ret void
}
"""

    def test_select_vector(self):
        fixture = self.select_loop_fixture()
        text = fixture.replace("i1 %c, <4 x i32> %a, <4 x i32> %b", "i32 %a, i32 %b, i32 %c0, i32 %n")
        text = text.split("  %s = select")[0] + """entry:
  %t0 = insertelement <4 x i32> <i32 poison, i32 16, i32 0, i32 poison>, i32 %a, i64 0
  %b0 = insertelement <4 x i32> %t0, i32 %c0, i64 3
  %t1 = insertelement <4 x i32> <i32 poison, i32 16, i32 0, i32 poison>, i32 %b, i64 0
  %b1 = insertelement <4 x i32> %t1, i32 %c0, i64 3
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i.next, %loop ]
  %w0 = insertelement <4 x i32> %b0, i32 %i, i64 2
  %w1 = insertelement <4 x i32> %b1, i32 %i, i64 2
  %c = icmp eq i32 %i, 7
  %s = select i1 %c, <4 x i32> %w0, <4 x i32> %w1
  call void asm sideeffect "; use $0", "s"(<4 x i32> %s)
  %i.next = add i32 %i, 1
  %cmp = icmp ult i32 %i.next, %n
  br i1 %cmp, label %loop, label %exit
exit:
  ret void
}
"""
        def check(src, asm=None):
            row, = verifier.cases("", src, lambda line: [asm or checked_assembly(src)])
            self.assertEqual(row[2], "select_vector")
            return row[3]

        self.assertIsNone(check(text.replace("%t1, i32 %c0", "%t1, i32 %a")))
        self.assertIsNone(check(text.replace("i32> %s)", "i32> %w0)")))
        self.assertIsNone(check(text, checked_assembly(text).replace("s[4:7]", "s[8:11]")))
        self.check_proofs(
            [check(text)[-1]],
            [check(text.replace("s0, s1", "s1, s0"))[-1], check(text.replace("s5, 16", "s5, 15"))[-1]],
        )

    def test_select_loop(self):
        old = self.select_loop_fixture()

        def pair(new):
            (row,) = verifier.cases(old, new)
            return row[3]

        new = old.replace("; CHECK-NEXT: s_wait_xcnt 0x0\n", "").replace(
            "s[4:7]", "s[8:11]"
        )
        for i in range(4, 8):
            new = new.replace(f" s{i},", f" s{i + 4},")
        left, right = checked_assembly(old), checked_assembly(new)

        def emitted(a, b):
            (row,) = verifier.cases(old, new, lambda line: (a, b))
            self.assertEqual(row[2], "select_loop")
            return row[3]

        self.assertIsNotNone(emitted(left, right))
        self.assertIsNone(emitted(left.replace("; use s[4:7]", "; use s[8:11]"), right))
        self.assertIsNone(emitted(left, right.replace(";;#ASMEND", "")))
        for bad in [
            old.replace("s[4:7]", "s[8:11]"),
            old.replace("; CHECK-NEXT: s_wait_xcnt 0x0\n", ""),
            new.replace("s10, s10, 1", "s10, s10, 2"),
        ]:
            self.assertIsNone(pair(bad))
        self.check_proofs([pair(new)[-1]], [pair(new.replace("s0, s1", "s1, s0"))[-1]])

    def test_full_word_byte_permutations(self):
        old = """; RUN: llc -mtriple=amdgpu12.50 -mattr=-real-true16 < %s | FileCheck %s
define amdgpu_kernel void @f(<32 x i8> %a) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_add_co_i32 s6, s2, s2
; CHECK-NEXT: v_perm_b32 v1, s6, s3, v0
; CHECK-NEXT: global_store_b32 v2, v1, s[0:1]
; CHECK-NEXT: s_endpgm
  ret void
}"""
        new = old.replace("s6", "s8")
        left, right = checked_assembly(old), checked_assembly(new)

        def emitted(a, b):
            (row,) = verifier.cases(old, new, lambda line: (a, b))
            self.assertEqual(row[2], "arithmetic_flow")
            return row[3]

        self.assertIsNotNone(emitted(left, right))
        self.assertIsNone(emitted(right, right))
        self.assertIsNone(emitted(left, right.replace("gfx1250", "gfx1251")))
        delayed = right.replace("s_endpgm", "s_delay_alu instid0(VALU_DEP_1)\ns_endpgm")
        self.assertIsNone(emitted(left, delayed))

    def test_scheduled_bytes(self):
        addr = "v_mov_b64_e32 v[4:5], 0"
        mask = "v_mov_b32_e32 v2, 0x6050400"
        low = "v_perm_b32 v0, s4, s5, v2"
        high = "v_perm_b32 v1, s5, s4, v2"
        tail = [
            "v_mov_b16_e32 v0.h, v1.l",
            "v_mov_b32_e32 v3, 0",
            "global_store_b128 v[4:5], v[0:3], off",
            "s_endpgm",
        ]
        old = [addr, mask, low, high] + tail
        new = [mask, high, low, addr] + tail
        bad = [mask, high, high.replace("v1", "v0"), addr] + tail
        self.check_proofs(
            [verifier.scheduled_kernel(old, new, False)[-1]],
            [verifier.scheduled_kernel(old, bad, False)[-1]],
        )
        with self.assertRaises(ValueError):
            verifier.scheduled_kernel(old, [mask, low, addr] + tail, False)

    def test_scheduled_mad(self):
        def ops(tmp, carry):
            return [
                "s_load_b64 s[0:1], s[4:5], 0x0 nv",
                "s_wait_kmcnt 0x0",
                f"s_add_co_i32 {tmp}, s0, 1",
                f"v_mad_u32 v1, {tmp}, s1, v0",
                f"v_add_co_u32 v2, {tmp}, {tmp}, v0",
                f"v_add_co_ci_u32_e64 v3, null, s1, 0, {carry}",
                "global_store_b32 v[2:3], v1, off",
                "s_endpgm",
            ]

        old, new = ops("s0", "s0"), ops("s6", "s6")
        self.check_proofs(
            [verifier.scheduled_kernel(old, new, False)[-1]],
            [verifier.scheduled_kernel(old, ops("s6", "s0"), False)[-1]],
        )
        for bad in [
            new[:1] + new[2:],
            new[:-2] + ["global_store_b32 v[1:2], v1, off offset:4", "s_endpgm"],
        ]:
            with self.assertRaises(ValueError):
                verifier.scheduled_kernel(old, bad, False)

    def test_scheduled_lds(self):
        prefix = [
            "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
            "s_mov_b64 s[64:65], 0",
            "v_nop",
            "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
            "s_load_b64 s[0:1], s[4:5], 0x10 nv",
        ]
        tail = [
            "v_dual_mov_b32 v2, s0 :: v_dual_mov_b32 v3, s0",
            "ds_store_2addr_b32 v1, v2, v3 offset1:1",
            "s_endpgm",
        ]
        address = "s_and_b32 s4, ttmp6, 15"
        move = "v_dual_mov_b32 v1, s4 :: v_dual_lshrrev_b32 v0, 8, v0"
        wait = "s_wait_kmcnt 0x0"
        old = prefix + ["s_wait_xcnt 0x0", address, move, wait] + tail
        new = (
            prefix
            + [address.replace("s4", "s6"), wait, move.replace("s4", "s6")]
            + tail
        )
        # SCC carries the comparison result and is not an address SGPR.
        test = ["s_cmp_eq_u32 s4, 0", "s_cselect_b32 s6, ttmp9, s4"]
        verifier.scheduled_kernel(new, prefix + test + new[len(prefix):], True)
        unsafe = prefix + [address, move, wait] + tail
        early = new[:4] + ["s_mov_b32 s65, s4"] + new[4:]
        self.check_proofs(
            [verifier.scheduled_kernel(old, new, True)[-1]],
            [
                verifier.scheduled_kernel(old, unsafe, True)[-1],
                verifier.scheduled_kernel(old, early, True)[-1],
            ],
        )
        for bad in [
            prefix + [wait, move.replace("v0, 8, v0", "v0, 8, v1")] + tail,
            prefix + [wait, move.replace("v0, 8", "v1, 8")] + tail,
            new[:-2] + ["ds_store_2addr_b32 v1, v2, v3 offset1:2", "s_endpgm"],
        ]:
            with self.assertRaises(ValueError):
                verifier.scheduled_kernel(old, bad, True)

    def test_lds_pointer_pair(self):
        prefix = [
            "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
            "s_mov_b64 s[64:65], 0",
            "v_nop",
            "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
        ]
        loads = [
            "s_clause 0x1",
            "global_load_b32 v1, v0, s[0:1] scale_offset",
            "global_load_b32 v2, v0, s[2:3] scale_offset",
        ]
        tail = [
            "s_wait_loadcnt 0x1",
            "ds_store_b32 v3, v1 offset:32",
            "s_wait_loadcnt 0x0",
            "ds_store_b32 v4, v2 offset:32",
            "s_endpgm",
        ]
        first = "s_load_b128 s[0:3], s[4:5], 0x8 nv"
        old = (
            prefix
            + [
                first,
                "v_and_b32_e32 v0, 0x3ff, v0",
                "s_wait_xcnt 0x0",
                "s_load_b64 s[4:5], s[4:5], 0x18 nv",
                "s_wait_kmcnt 0x0",
            ]
            + loads
            + ["v_dual_mov_b32 v3, s4 :: v_dual_mov_b32 v4, s5"]
            + tail
        )
        new = (
            prefix
            + [
                "s_clause 0x1",
                first,
                "s_load_b64 s[6:7], s[4:5], 0x18 nv",
                "s_wait_xcnt 0x0",
                "s_mov_b32 s4, 0x3ff",
                "s_wait_kmcnt 0x0",
                "v_dual_mov_b32 v3, s6 :: v_dual_bitop2_b32 v0, s4, v0 bitop3:0x40",
            ]
            + loads
            + ["v_mov_b32_e32 v4, s7"]
            + tail
        )

        def pair(lines):
            return verifier.lds_pointer_pair(old, lines)[-1]

        for bad in [
            new[:7] + new[8:],
            [x.replace("v4, s7", "v4, s6") for x in new],
            [x.replace("v3, v1", "v3, v2") for x in new],
            [x.replace("s[2:3] scale_offset", "s[0:1] scale_offset") for x in new],
        ]:
            with self.assertRaises(ValueError):
                pair(bad)
        self.check_proofs(
            [pair(new)], [pair([x.replace("0x3ff", "0x1ff") for x in new])]
        )

    def test_reduction_scratch(self):
        old = [
            "v_or_b32_e32 v0, v0, v2",
            "v_or_b32_e32 v1, v1, v3",
            "v_or_b32_e32 v0, v0, v1",
        ]
        new = ["v_or_b32_e32 v1, v1, v3", "v_or3_b32 v0, v0, v2, v1"]
        tail = [
            "v_alignbit_b32 v1, s4, v0, 16",
            "v_or_b32_e32 v0, v0, v1",
            "s_setpc_b64 s[30:31]",
        ]
        for bad in (
            tail[1:],
            [tail[0].replace("v0", "v1"), *tail[1:]],
            ["global_store_b64 v0, v[0:1], s[4:5]", *tail],
        ):
            with self.assertRaises(ValueError):
                verifier.compare_slices(old + bad, new + bad)
        good = verifier.compare_slices(old + tail, new + tail)[1][-1]
        wrong = [new[0], new[1].replace("v2", "v3")]
        self.check_proofs([good], [verifier.compare_slices(old + tail, wrong + tail)[1][-1]])

    def test_reduction_output(self):
        def source(ops):
            return """; RUN: llc -global-isel=1 -mtriple=amdgpu12.00 -mattr=-real-true16 < %s | FileCheck %s
define i16 @f(<8 x i16> %v) {
; CHECK-LABEL: f:
; CHECK-NEXT: v_or_b32_e32 v1, v1, v3
; CHECK-NEXT: """ + ops + """
; CHECK-NEXT: v_alignbit_b32 v1, s0, v0, 16
; CHECK-NEXT: s_delay_alu instid0(VALU_DEP_1)
; CHECK-NEXT: v_or_b32_e32 v0, v0, v1
; CHECK-NEXT: s_setpc_b64 s[30:31]
  %r = call i16 @llvm.vector.reduce.or.v8i16(<8 x i16> %v)
  ret i16 %r
}"""

        before = source("v_or_b32_e32 v0, v0, v2\n; CHECK-NEXT: v_or_b32_e32 v0, v0, v1")
        after = source("v_or3_b32 v0, v0, v2, v1")
        target = "amdgpu12.00-unknown-unknown-unknown-gfx1200"
        left, right = (checked_assembly(s, target) for s in (before, after))
        row, = verifier.cases(before, after, lambda _: (left, right))
        self.assertIsNotNone(row[3], row[4])
        for pair in (
            (left.replace("v3", "v2"), right),
            (left, right.replace("DEP_1", "DEP_2")),
            (left, right.replace("s[30:31]", "s[28:29]")),
        ):
            row, = verifier.cases(before, after, lambda _: pair)
            self.assertIsNone(row[3])

    def test_shader_output(self):
        ir = """; RUN: llc -global-isel=1 -mtriple=amdgpu9.50 < %s | FileCheck %s
define amdgpu_ps float @f(i32 %a, i32 %b) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: v_xor_b32_e32 v0, v0, v1
; CHECK-NEXT: s_delay_alu instid0(VALU_DEP_1)
; CHECK-NEXT: ; return to shader part epilog
  %x = xor i32 %a, %b
  %r = bitcast i32 %x to float
  ret float %r
}"""
        asm = checked_assembly(ir, "amdgpu9.50-unknown-unknown-unknown-gfx950")
        (row,) = verifier.cases("", ir, lambda line: [asm])
        self.assertIsNotNone(row[3], row[4])
        for bad in (
            asm.replace("gfx950", "gfx1250"),
            asm.replace("v1", "v2"),
            asm.replace("DEP_1", "DEP_2"),
        ):
            (row,) = verifier.cases("", ir, lambda line: [bad])
            self.assertIsNone(row[3])
        old = ir.replace("v0, v1", "v1, v0")
        (row,) = verifier.cases(old, ir, lambda line: [asm, asm])
        self.assertIn("emitted assembly", row[4])
        (row,) = verifier.cases(old, ir, lambda line: [asm.replace("v0, v1", "v1, v0"), asm])
        self.assertIsNotNone(row[3], row[4])

    def test_bitop_selector_output(self):
        for cmd, signature in (
            ("-global-isel -mtriple=amdgpu9.50--", "half"),
            ("-global-isel=0 -mtriple=amdgpu9.50--", "amdgpu_ps half"),
            ("-O0 -mtriple=amdgpu9.50--", "amdgpu_ps half"),
            ("-global-isel -mtriple=amdgpu12.50-- -mattr=-real-true16", "half"),
            ("-global-isel=0 -mtriple=amdgpu12.50-- -mattr=+real-true16", "half"),
        ):
            after = f"""; RUN: llc {cmd} < %s | FileCheck %s
define {signature} @f(i16 %a, i16 %b, i16 %c) {{
; CHECK-LABEL: f:
; CHECK-NEXT: v_bitop3_b32 v0, v0, v2, v1 bitop3:0x96
  %x = xor i16 %a, %b
  %y = xor i16 %x, %c
  %r = bitcast i16 %y to half
  ret half %r
}}"""
            before = after.replace(
                "v_bitop3_b32 v0, v0, v2, v1 bitop3:0x96",
                "v_xor_b32_e32 v0, v0, v1\n; CHECK-NEXT: v_xor_b32_e32 v0, v0, v2",
            )
            target = (
                "amdgpu9.50-unknown-unknown-unknown-gfx950"
                if "9.50" in cmd else "amdgpu12.50-unknown-unknown-unknown-gfx1250"
            )
            left, right = (checked_assembly(s, target) for s in (before, after))
            row, = verifier.cases(before, after, lambda _: (left, right))
            self.assertIsNotNone(row[3], row[4])
            for pair in (("", right), (left, right.replace("0x96", "0x97"))):
                row, = verifier.cases(before, after, lambda _: pair)
                self.assertIsNone(row[3])

    def test_field_assembly(self):
        triple = "amdgpu9.00-amd-amdpal"
        target = f'"{triple}-unknown-gfx900"'

        def sample(op, wide):
            text = fixture(op).replace("-mtriple=amdgcn", f"-global-isel -mtriple={triple}")
            if wide:
                text = text.replace("i32", "i65").replace(
                    "  ret", "; CHECK-NEXT: v_mov_b32_e32 v2, 0\n  ret"
                )
            asm = checked_assembly(text).split("\n", 1)[1]
            return text, f".amdgcn_target {target}\n{asm}\n.amd_amdgpu_isa {target}"

        for left, right, wide in [
            ("v_bfe_u32 v1, v1, 0, 10", "v_and_b32_e32 v1, 0x3ff, v1", True),
            ("s_bfe_u32 s0, ttmp8, 0x190000", "s_and_b32 s0, ttmp8, 0x1ffffff", False),
        ]:
            before, base = sample(left, wide)
            after, head = sample(right, wide)

            def check(a, b):
                row, = verifier.cases(before, after, lambda _: [a, b])
                return row[3]

            self.assertIsNotNone(check(base, head))
            self.assertIsNone(check(base.replace("gfx900", "gfx906"), head))
            self.assertIsNone(check(base, head.replace(right, left)))
            self.assertIsNone(check(head, head))

    def test_wide_vector_field(self):
        before = ["v_bfe_u32 v1, v1, 0, 10", "v_lshl_or_b32 v1, v2, 10, v1"]
        after = ["v_lshlrev_b32_e32 v4, 10, v2", "v_and_or_b32 v1, v1, 0x3ff, v4"]
        tail = ["v_ashrrev_i32_e32 v2, 31, v2"]

        def pair(ops):
            return verifier.wide_change(before + tail, ops + tail, live_in="v0")[-1]

        good = pair(after)
        self.assertEqual(good[1][0], "v0")
        self.check_proofs(
            [good],
            [pair(after + ["v_mov_b32_e32 v0, 0"]), pair([after[0].replace("10", "9"), after[1]])],
        )
        with self.assertRaisesRegex(ValueError, "missing output"):
            verifier.wide_change(before + tail, after + tail)

    def test_wide_scalar_field(self):
        def pair(mask="0x3fff"):
            before = ["s_bfe_u64 s[0:1], s[0:1], 0x2e0000"]
            after = [f"s_and_b32 s1, s1, {mask}"]
            tail = ["s_or_b64 s[0:1], s[0:1], s[4:5]", "s_ashr_i64 s[2:3], s[2:3], 18"]
            return verifier.wide_change(before + tail, after + tail)[-1]

        self.check_proofs([pair()], [pair("0x1fff")])

    def test_wide_shader_logic(self):
        body = """define amdgpu_ps double @f(i64 inreg %a, i64 inreg %b, i32 inreg %c) {
  %z = zext i32 %c to i64
  %x = xor i64 %a, %z
  %y = or i64 %x, 1234567890123
  %t = and i64 %y, %b
  %n = xor i64 %t, -1
  %r = bitcast i64 %n to double
  ret double %r
}"""

        def pair(imm="0x11f71fb04cb", lo=0, hi=1):
            ops = [
                "s_xor_b32 s0, s0, s4",
                f"s_or_b64 s[0:1], s[0:1], {imm}",
                "s_nand_b64 s[0:1], s[0:1], s[2:3]",
                f"v_dual_mov_b32 v0, s{lo} :: v_dual_mov_b32 v1, s{hi}",
            ]
            return verifier.added(body, ops)[-1]

        self.check_proofs([pair()], [pair("0x11e71fb04cb"), pair(lo=1, hi=0)])
        with self.assertRaisesRegex(ValueError, "immediate outside i64"):
            pair("0x10000000000000000")
        with self.assertRaisesRegex(ValueError, "unsupported wide operand"):
            pair("s4")

    def test_scalar_xnor_output(self):
        for arch, gfx in (("9.00", "900"), ("9.06", "906"), ("10.10", "1010"), ("11.00", "1100")):
            flag = " -amdgpu-enable-delay-alu=0" if arch == "11.00" else ""
            after = f"""; RUN: llc -global-isel -mtriple=amdgpu{arch}{flag} < %s | FileCheck %s
define amdgpu_ps i32 @f(<2 x i16> inreg %a, <2 x i16> inreg %b) {{
; CHECK-LABEL: f:
; CHECK-NEXT: s_xnor_b32 s0, s0, s1
; CHECK-NEXT: ; return to shader part epilog
  %x = xor <2 x i16> %a, %b
  %n = xor <2 x i16> %x, splat (i16 -1)
  %r = bitcast <2 x i16> %n to i32
  ret i32 %r
}}"""
            before = after.replace(
                "s_xnor_b32 s0, s0, s1",
                "s_xor_b32 s0, s0, s1\n; CHECK-NEXT: s_xor_b32 s0, s0, -1",
            )
            target = f"amdgpu{arch}-unknown-unknown-unknown-gfx{gfx}"
            left, right = (checked_assembly(s, target) for s in (before, after))
            row, = verifier.cases(before, after, lambda _: (left, right))
            self.assertIsNotNone(row[3], row[4])
            for pair in (("", right), (left, right.replace("s1", "s2"))):
                row, = verifier.cases(before, after, lambda _: pair)
                self.assertIsNone(row[3])

    def test_packed_xnor(self):
        ir = """define amdgpu_ps float @f(<2 x i16> %a, <2 x i16> %b) {
  %x = xor <2 x i16> %a, %b
  %n = xor <2 x i16> %x, splat (i16 -1)
  %r = bitcast <2 x i16> %n to float
  ret float %r
}"""
        good = ["v_xnor_b32_e32 v0, v0, v1"]
        bad = ["v_xor3_b32 v0, v0, v1, 0xffff"]
        self.check_proofs(
            [verifier.added(ir, good)[-1]], [verifier.added(ir, bad)[-1]]
        )
        with self.assertRaisesRegex(ValueError, "unsupported IR operation"):
            verifier.added(ir.replace("i16 -1", "i16 -2"), good)

    def test_scalar_complements(self):
        def pair(op, fused):
            before = [f"s_{op}_b32 s0, s0, s1", "s_xor_b32 s0, s0, -1"]
            after = [f"s_{fused}_b32 s0, s0, s1"]
            return verifier.compare_slices(before, after)[1][-1]

        negate = verifier.compare_slices(
            ["s_not_b32 s0, s0", "s_xor_b32 s0, s0, s1"],
            ["s_xnor_b32 s0, s1, s0"],
        )[1][-1]
        vector = verifier.compare_slices(
            ["v_xor3_b32 v0, v0, v1, -1"], ["v_xnor_b32_e32 v0, v0, v1"]
        )[1][-1]
        self.check_proofs(
            [negate, vector, pair("xor", "xnor"), pair("and", "nand"), pair("or", "nor")],
            [pair("and", "nor")],
        )

    def test_bitop_and_lds(self):
        bitop = ["v_bitop3_b16 v0, v0, v2, v1 bitop3:0x96"]
        xor = ["v_xor3_b32 v0, v0, v1, v2"]
        kind, low = verifier.compare_slices(bitop, xor)
        self.assertEqual(kind, "low16")
        read = "ds_read_b64_tr_b16 v[0:1], v1"
        base = "v_add_u32_e32 v1, 0x10000, v0"
        for lines in ([read], [base, read, read]):
            with self.assertRaisesRegex(ValueError, "unresolved LDS"):
                verifier.lds_addresses(lines)
        old = ["v_add_u32_e32 v1, 0x10100, v0", read]

        def offset(n):
            return verifier.compare_slices(old, [base, f"{read} offset:{n}"])[1][-1]

        folded = verifier.compare_slices(
            ["v_or_b32_e32 v0, v1, v0", "v_xor_b32_e32 v0, v0, v1"],
            ["v_bitop3_b32 v0, v1, v1, v0 bitop3:0x36"],
        )[1]
        self.check_proofs([low[-1], folded[-1], offset(256)], [offset(255)])

    def test_fdot2(self):
        source = """; RUN: llc -mtriple=amdgpu9.50 -denormal-fp-math=ieee < %s | FileCheck %s
define float @f(<2 x half> %a, <2 x half> %b, float %acc, float %y) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)
; CHECK-NEXT: v_dot2c_f32_f16_e32 v2, v0, v1
; CHECK-NEXT: v_max_f32_e32 v0, v3, v3
; CHECK-NEXT: s_nop 1
; CHECK-NEXT: v_min_f32_e32 v0, v2, v0
; CHECK-NEXT: s_setpc_b64 s[30:31]
  %a0 = extractelement <2 x half> %a, i64 0
  %a1 = extractelement <2 x half> %a, i64 1
  %b0 = extractelement <2 x half> %b, i64 0
  %b1 = extractelement <2 x half> %b, i64 1
  %ea0 = fpext half %a0 to float
  %ea1 = fpext half %a1 to float
  %eb0 = fpext half %b0 to float
  %eb1 = fpext half %b1 to float
  %m1 = fmul contract float %ea1, %eb1
  %m0 = fmul contract float %ea0, %eb0
  %s1 = fadd contract float %m1, %acc
  %s0 = fadd contract float %m0, %s1
  %r = call float @llvm.minnum.f32(float %s0, float %y)
  ret float %r
}"""
        canonical = (
            source.replace(", float %y", "")
            .replace("llvm.minnum", "llvm.canonicalize")
            .replace("%r", "%c")
            .replace("9.50", "11.00")
            .replace("v_dot2c_f32_f16_e32", "v_dot2acc_f32_f16")
            .replace("; CHECK-NEXT: v_max_f32_e32 v0, v3, v3\n", "")
            .replace("s_nop 1", "s_delay_alu instid0(VALU_DEP_1)")
            .replace("v_min_f32_e32 v0, v2, v0", "v_mov_b32_e32 v0, v2")
        )
        asm = checked_assembly(source, "amdgpu9.50-unknown-unknown-unknown-gfx950")

        def extract(text, actual=None):
            output = (lambda line: ("", actual)) if actual else None
            (row,) = verifier.cases("", text, output)
            return row[3]

        for bad in (
            source.replace("9.50", "9.06"),
            source.replace("ieee", "positive-zero"),
            source.replace("%ea1, %eb1", "%ea0, %eb1"),
            source.replace("v2, v0, v1", "v3, v0, v1"),
            source.replace("; CHECK-NEXT: v_max_f32_e32 v0, v3, v3\n", ""),
            source.replace("v0, v2, v0", "v0, v0, v2"),
            canonical.replace("v0, v2", "v0, v1"),
        ):
            self.assertIsNone(extract(bad))
        self.assertIsNone(extract(source, asm.replace("gfx950", "gfx906")))
        self.assertIsNone(extract(source, asm.replace("v3, v3", "v2, v2")))
        self.check_proofs([extract(source, asm)[-1], extract(canonical)[-1]], [])

    def test_clamp_select(self):
        ir = """define float @f(float %x, float %y, i1 %c) {
%a = call float @llvm.amdgcn.fmed3.f32(float %x, float 0.0, float 1.0)
%b = call float @llvm.amdgcn.fmed3.f32(float %y, float 0.0, float 1.0)
%r = select i1 %c, float %a, float %b
ret float %r
}"""
        ops = [
            "v_and_b32_e32 v2, 1, v2",
            "v_cmp_eq_u32_e32 vcc_lo, 1, v2",
            "v_cndmask_b32_e32 v0, v1, v0, vcc_lo",
            "v_max_num_f32_e64 v0, v0, v0 clamp",
            "s_setpc_b64 s[30:31]",
        ]
        with self.assertRaises(ValueError):
            verifier.clamp_select(ir.replace("1.0", "2.0").splitlines(), ops)
        swapped = ir.replace("%a, float %b", "%b, float %a")
        self.check_proofs(
            [verifier.clamp_select(ir.splitlines(), ops)[-1]],
            [verifier.clamp_select(swapped.splitlines(), ops)[-1]],
        )

    def test_bf8_constant(self):
        ir = """; RUN: llc < %s -mtriple=amdgpu9.00-amd-amdhsa | FileCheck %s
define i16 @f() {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: v_mov_b32_e32 v0, 0xfb7b
; CHECK-NEXT: s_setpc_b64 s[30:31]
  %r = call <2 x i8> @llvm.convert.to.arbitrary.fp.v2i8.v2f16(
      <2 x half> <half +inf, half -inf>, metadata !"Float8E5M2", metadata !"round.tonearest", i1 true)
  %bits = bitcast <2 x i8> %r to i16
  ret i16 %bits
}"""
        asm = """.amdgcn_target "amdgpu9.00-amd-amdhsa-unknown-gfx900"
f:
  v_mov_b32_e32 v0, 0xfc7c
  s_setpc_b64 s[30:31]
.Lfunc_end0:
"""

        def extract(source, output=None):
            read = None if output is None else lambda line: [output]
            (row,) = verifier.cases("", source, read)
            self.assertEqual(row[2], "bf8_constant")
            return row[3]

        self.assertIsNone(extract(ir.replace("+inf, half -inf", "-inf, half +inf")))
        self.assertIsNone(extract(ir, asm.replace("gfx900", "gfx901")))
        self.assertIsNone(extract(ir, asm + asm[asm.index("f:") :]))
        proofs = {
            extract(ir)[-1]: "case1",
            extract(ir, asm)[-1]: "case2",
            extract(ir.replace("i1 true", "i1 false"), asm)[-1]: "case3",
        }
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(
                verifier,
                "prepare_model",
                return_value=ROOT,
            ),
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "MISMATCH", "case3": "PROVED"},
            )

    def test_fp8_infinity(self):
        ir = """define i8 @f(float %x) {
%r = call i8 @llvm.convert.to.arbitrary.fp.i8.f32(float %x, metadata !"Float8E5M2", metadata !"round.tonearest", i1 true)
ret i8 %r
}""".splitlines()
        ops = [
            "v_dual_cndmask_b32 v3, 0, v6 :: v_dual_lshrrev_b32 v4, 24, v0",
            "s_mov_b32 s0, 0x80",
            "v_dual_add_nc_u32 v3, v5, v3 :: v_dual_bitop2_b32 v4, s0, v4 bitop3:0x40",
            "v_or_b32_e32 v2, 0x7c, v4",
            "v_cmp_class_f32_e64 vcc_lo, v0, 0x204",
            "v_cndmask_b32_e32 v1, v1, v2, vcc_lo",
            "v_cmp_o_f32_e32 vcc_lo, v0, v0",
            "v_cndmask_b32_e32 v0, 0x7e, v1, vcc_lo",
            "s_set_pc_i64 s[30:31]",
        ]

        def rows(ops, output=None, *, target="12.50", strict=False):
            lines = [
                f"; RUN: llc -mtriple=amdgpu{target} < %s | FileCheck %s",
                ir[0].replace(" {", " strictfp {") if strict else ir[0],
                "; CHECK-LABEL: f:",
                "; CHECK: ; %bb.0:",
            ]
            lines.extend("; CHECK-NEXT: " + op for op in ops)
            return list(verifier.cases("", "\n".join(lines + ir[1:]), output))

        def extract(*args, **kwargs):
            return rows(*args, **kwargs)[0][3]

        inf, quiet, signaling, missing_zero = rows(ops)
        self.assertEqual(missing_zero[2:4], ("fp8_zero", None))
        zero_ops = ops[:4] + [
            "v_cmp_eq_f32_e32 vcc_lo, 0, v0",
            "v_cndmask_b32_e32 v1, v1, v4, vcc_lo",
        ] + ops[4:]
        zero = rows(zero_ops)[-1]
        self.assertEqual(zero[2], "fp8_zero")
        self.check_proofs([zero[3][-1]], [])
        for i, old, new in [
            (4, "0, v0", "0, v1"),
            (4, "0, v0", "1, v0"),
            (5, "v4", "v3"),
            (5, "vcc_lo", "s0"),
            (7, "v1, v1", "v1, v3"),
        ]:
            changed = zero_ops.copy()
            changed[i] = changed[i].replace(old, new)
            inf_row, _, _, zero_row = rows(changed)
            self.assertEqual(inf_row[3][-1], inf[3][-1])
            self.assertIsNone(zero_row[3])
        self.assertEqual([r[2] for r in (inf, quiet, signaling)], ["fp8_inf", "fp8_nan", "fp8_nan"])
        self.assertEqual(quiet[3][-1], ("fp8_nan", 32, "bf8", 0x7E, "quiet", True))
        self.assertEqual(signaling[3][-1], ("fp8_nan", 32, "bf8", 0x7E, "signaling", False))
        _, changed_quiet, changed_signaling, _ = rows([op.replace("0x7e", "0xfd") for op in ops])
        bad = extract(ops)[-1]
        fixed = extract([op.replace("0x7c", "0x7b") for op in ops])[-1]
        for target in ("12.50", "13.10"):
            row = extract(ops, target=target, strict=True)
            self.assertIn("strictfp", row[0][0])
            self.assertEqual(row[-1], bad)
            self.assertIsNone(extract(ops[1:], target=target, strict=True))
        self.assertIsNone(extract(ops, target="13.10"))
        gfx12 = '.amd_amdgpu_isa "amdgpu12.50-unknown-unknown-unknown-gfx1250"\n'
        gfx13 = '.amd_amdgpu_isa "amdgpu13.10-unknown-unknown-unknown-gfx1310"\n'
        body = "f:\n" + "\n".join(ops) + "\n.Lfunc_end0:\n"
        asm = gfx12 + body
        self.assertIsNone(extract(ops, lambda _: [body]))
        self.assertIsNone(extract(ops, lambda _: [gfx13 + body]))
        self.assertIsNone(extract(ops, lambda _: [asm], target="13.10", strict=True))
        self.assertEqual(
            extract(ops, lambda _: [gfx13 + body], target="13.10", strict=True)[-1], bad
        )
        self.assertEqual(
            extract(ops, lambda _: [asm.replace("0x7c", "0x7b")])[-1], fixed
        )
        self.assertIsNone(extract(ops, lambda _: [asm.replace("f:", "g:")]))
        for i, old, new in [
            (0, "24", "23"),
            (1, "0x80", "0x40"),
            (2, "0x40", "0x54"),
            (4, "0x204", "0x200"),
            (5, "v1, v2", "v2, v1"),
            (6, "v0, v0", "v0, v1"),
        ]:
            self.assertIsNone(
                extract(ops[:i] + [ops[i].replace(old, new)] + ops[i + 1 :])
            )
        self.assertIsNone(extract(ops[:5] + ["v_or_b32_e32 v2, 0x7b, v1"] + ops[5:]))
        with self.assertRaises(ValueError):
            verifier.fp8_infinity([s.replace("i1 true", "i1 false") for s in ir], ops)
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            verifier,
            "prepare_model",
            return_value=ROOT,
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), {
                    bad: "case1", fixed: "case2",
                    quiet[3][-1]: "case3", signaling[3][-1]: "case4",
                    changed_quiet[3][-1]: "case5", changed_signaling[3][-1]: "case6",
                }),
                {
                    "case1": "MISMATCH", "case2": "PROVED",
                    "case3": "PROVED", "case4": "MISMATCH",
                    "case5": "MISMATCH", "case6": "PROVED",
                },
            )
            with patch.object(verifier, "check", return_value={}):
                self.assertEqual(verifier.verify(Path(tmp), {bad: "case1", signaling[3][-1]: "case2"}), {})
        totals = Counter({("fp8_inf", "MISMATCH"): 1, ("fp8_inf", "PROVED"): 1, ("fp8_nan", "MISMATCH"): 1})
        self.assertEqual(verifier.result_summary(totals)[1], 1)
        draft = verifier.render_comment(
            ROOT / "docs/PR-comment-template.md", "a" * 40, "b" * 40, totals, "c" * 40
        )
        self.assertIn("both signs of infinity", draft)
        self.assertIn("NaN class", draft)

    def test_fp8_half_pair(self):
        ir = """define <2 x i8> @f(<2 x half> %x) {
%r = call <2 x i8> @llvm.convert.to.arbitrary.fp.v2i8.v2f16(<2 x half> %x, metadata !"Float8E5M2", metadata !"round.tonearest", i1 true)
ret <2 x i8> %r
}""".splitlines()
        ops = [
            "v_lshrrev_b16 v2.l, 8, v0.l",
            "v_and_b16 v2.l, v2.l, 0x80",
            "v_lshrrev_b32_e32 v5, 31, v0",
            "v_lshlrev_b16 v5.l, 7, v5.l",
            "v_or_b16 v2.h, v5.l, 0x7c",
            "v_cmp_class_f16_e64 s0, v0.h, 0x204",
            "v_cndmask_b16 v1.l, v1.l, v2.h, s0",
            "v_or_b16 v2.l, v2.l, 0x7c",
            "v_cmp_class_f16_e64 s0, v0.l, 0x204",
            "v_cmp_o_f16_e32 vcc_lo, v0.h, v0.h",
            "v_cndmask_b16 v1.h, v1.h, v2.l, s0",
            "v_cndmask_b16 v0.h, 0x7e, v1.l, vcc_lo",
            "v_cmp_o_f16_e32 vcc_lo, v0.l, v0.l",
            "v_lshlrev_b16 v1.l, 8, v0.h",
            "v_cndmask_b16 v0.l, 0x7e, v1.h, vcc_lo",
            "v_bitop3_b16 v0.l, v0.l, v1.l, 0xff bitop3:0xec",
            "v_and_b16 v1.l, v0.h, 0xff",
            "s_set_pc_i64 s[30:31]",
        ]
        self.assertEqual(verifier.fp8_infinity(ir, ops)[-1][3], 0x7C)
        zeros = ops[:5] + [
            "v_cmp_eq_f16_e32 vcc_lo, 0, v0.h",
            "v_cndmask_b16 v1.l, v1.l, v5.l, vcc_lo",
            "v_cmp_eq_f16_e32 vcc_lo, 0, v0.l",
            "v_cndmask_b16 v1.h, v1.h, v2.l, vcc_lo",
        ] + ops[5:]
        verifier.fp8_infinity(ir, zeros, check_zero=True)
        zeros[6] = zeros[6].replace("v5.l", "v2.l")
        with self.assertRaises(ValueError):
            verifier.fp8_infinity(ir, zeros, check_zero=True)
        for i, old, new in [
            (2, "31", "30"),
            (4, "v5.l", "v2.l"),
            (5, "v0.h", "v0.l"),
            (7, "0x7c", "0x7b"),
            (13, "8", "7"),
            (15, "0xec", "0xff"),
            (16, "v0.h", "v0.l"),
        ]:
            with self.assertRaises(ValueError):
                verifier.fp8_infinity(
                    ir, ops[:i] + [ops[i].replace(old, new)] + ops[i + 1 :]
                )

    def test_loop_alignment(self):
        text = """; RUN: llc -mtriple=amdgpu9.50-amd-amdhsa < %s | FileCheck %s
define amdgpu_kernel void @f(double %x, i32 %n) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %entry
; CHECK-NEXT: .p2align 6
; CHECK-NEXT: .LBB0_1: ; %body
; CHECK-NEXT: ; =>This Inner Loop Header: Depth=1
; CHECK-NEXT: v_mul_f64 v[0:1], v[0:1], v[0:1]
; CHECK-NEXT: s_add_i32 s1, s1, 1
; CHECK-NEXT: s_cmp_ge_i32 s1, s0
; CHECK-NEXT: s_cbranch_scc0 .LBB0_1
; CHECK-NEXT: s_endpgm
entry:
  br label %header
header:
  %i = phi i32 [ 0, %entry ], [ %i.next, %body ]
  %acc = phi double [ %x, %entry ], [ %acc.next, %body ]
  %cmp = icmp slt i32 %i, %n
  br i1 %cmp, label %body, label %exit
body:
  %acc.next = fmul double %acc, %acc
  %i.next = add i32 %i, 1
  br label %header, !llvm.loop !0
exit:
  ret void
}
!0 = distinct !{!0, !1}
!1 = !{!"llvm.loop.align", i32 64}
"""
        asm = '.amdgcn_target "amdgpu9.50-amd-amdhsa-unknown-gfx950"\nf:\n'
        asm += "\n".join(verifier.checks(text, {"CHECK"}, full=True)) + "\n.Lfunc_end0:\n"

        def extract(src, actual=None):
            output = (lambda _: [actual]) if actual else None
            (row,) = verifier.cases("", src, output)
            self.assertEqual(row[2], "loop_align")
            return row[3] and row[3][-1]

        default = text.replace(", !llvm.loop !0", "").replace(".p2align 6", ".p2align 5, , 4")
        self.assertIsNone(extract(text, asm.replace("align 6", "align 6, , 4")))
        self.assertIsNone(extract(text.replace("align 6", "align 6, , 4")))
        self.assertIsNone(extract(text.replace("!0, !1", "!0, !2")))
        self.assertIsNone(extract(text.replace("i32 64", "i32 128")))
        self.assertIsNone(extract(text.replace("scc0 .LBB0_1", "scc0 .LBB0_2")))
        self.assertIsNone(extract(default.replace(", , 4", "")))
        self.check_proofs(
            [extract(text, asm.replace("align 6", "align\t6")), extract(default)],
            [("loop_align", 64, 6, 4), ("loop_align", 0, 5, 0)],
        )

    def test_xor_shuffle(self):
        source = """define i32 @f(i32 %val) {
%lo = call i32 @llvm.amdgcn.mbcnt.lo(i32 -1, i32 0)
%lane = call i32 @llvm.amdgcn.mbcnt.hi(i32 -1, i32 %lo)
%add = add i32 %lane, 8
%end = and i32 %add, -8
%dst = xor i32 %lane, 8
%inrange = icmp slt i32 %dst, %end
%src = select i1 %inrange, i32 %dst, i32 %lane
%idx = shl i32 %src, 2
%result = call i32 @llvm.amdgcn.ds.bpermute(i32 %idx, i32 %val)
ret i32 %result
}"""
        plain = source[:source.index("%add")] + """%idx = xor i32 %lane, 16
%result = call i32 @llvm.amdgcn.wave.shuffle.i32(i32 %val, i32 %idx)
ret i32 %result
}"""

        def extract(src, op, cpu="12.50"):
            triple = f"amdgpu{cpu}-amd-amdhsa"
            run = f"; RUN: opt -mtriple={triple} -passes=instcombine -S < %s | FileCheck %s --check-prefixes=GFX"
            target = f"""target triple = "{triple}"
define i32 @f(i32 %val) {{
%r = call i32 @llvm.amdgcn.{op}
ret i32 %r
}}"""
            (row,) = verifier.shuffle_cases("", run + "\n" + src, lambda _: target)
            return row[3] and row[3][-1]

        xor = "permlane.xor.i32(i32 %val, i32 8, i32 8)"
        cross = "permlanex16.i32(i32 poison, i32 %val, i32 1985229328, i32 -19088744, i1 false, i1 false)"
        dpp = "update.dpp.i32(i32 poison, i32 %val, i32 356, i32 15, i32 15, i1 true)"
        self.assertIsNone(extract(source, xor, "11.00"))
        self.assertIsNone(extract(source.replace("%src, 2", "%src, 1"), xor))
        self.assertIsNone(extract(source, dpp.replace("15", "7")))
        self.assertIsNone(extract(plain, cross.replace("false", "true")))
        self.check_proofs(
            [
                extract(source, xor),
                extract(plain, cross, "11.00"),
                extract(plain.replace("%lane, 16", "%lane, 4"), dpp),
            ],
            [
                extract(source, xor.replace("8)", "32)")),
                extract(plain, cross.replace("x16", "16")),
            ],
        )

    def test_shuffle_wrap(self):
        run = "; RUN: opt -mtriple=amdgpu11.00-amd-amdhsa -passes=instcombine -S < %s | FileCheck %s --check-prefixes=GFX11"
        source = """define i32 @f(i32 %val) {
  %lo = call i32 @llvm.amdgcn.mbcnt.lo(i32 -1, i32 0)
  %i = call i32 @llvm.amdgcn.mbcnt.hi(i32 -1, i32 %lo)
  %idx = add i32 %i, 35
  %r = call i32 @llvm.amdgcn.wave.shuffle.i32(i32 %val, i32 %idx)
  ret i32 %r
}"""
        target = """define i32 @f(i32 %val) {
  %r = call i32 @llvm.amdgcn.ds.swizzle(i32 %val, i32 49248)
  ret i32 %r
}"""

        def extract(run, src, dst):
            if dst:
                if "+wavefrontsize64" in run:
                    dst = (
                        dst.replace("%val) {", "%val) #0 {")
                        + '\nattributes #0 = { "target-features"="+wavefrontsize64" }'
                    )
                dst = 'target triple = "amdgpu11.00-amd-amdhsa"\n' + dst
            (row,) = verifier.shuffle_cases(
                "", run + "\n" + src, (lambda _: dst) if dst else None
            )
            return row[3] and row[3][-1]

        self.assertIsNone(extract(run, source, None))
        self.assertIsNone(extract(run, source, target.replace("49248", "49249")))
        self.assertIsNone(
            extract(run, source, target.replace("ret i32 %r", "ret i32 %val"))
        )
        self.assertIsNone(
            extract(
                run,
                source,
                target.replace(
                    "ds.swizzle(i32 %val, i32 49248)", "ds.bpermute(i32 %val, i32 %val)"
                ),
            )
        )
        self.assertIsNone(
            extract(
                run, source, source.replace("add i32 %i, 35", "add nuw nsw i32 %i, -1")
            )
        )
        w64 = run.replace("-passes", "-mattr=+wavefrontsize64 -passes")
        add1 = source.replace(", 35", ", 1")
        rotate1 = target.replace("49248", "49184")
        swap = target.replace("ds.swizzle(i32 %val, i32 49248)", "permlane64.i32(i32 %val)")
        xor = source.replace("add i32 %i, 35", "xor i32 %i, 32")
        self.assertIsNone(extract(run, xor, swap))
        proofs = {
            extract(run, source, target): "case1",
            extract(run, add1, rotate1): "case2",
            extract(w64, add1, rotate1): "case3",
            extract(run, add1, target): "case4",
            extract(w64, xor, swap): "case5",
            extract(w64, xor.replace(", 32", ", 16"), swap): "case6",
        }
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            verifier,
            "prepare_model",
            return_value=ROOT,
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "PROVED", "case5": "PROVED"},
            )

    def test_fp8_four_lanes(self):
        ir = """define <4 x i8> @f(<4 x float> %x) {
%r = call <4 x i8> @llvm.convert.to.arbitrary.fp.v4i8.v4f32(<4 x float> %x, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true)
ret <4 x i8> %r
}""".splitlines()
        ops = []
        for i in range(4):
            ops.extend(
                [
                    f"v_lshrrev_b32_e32 v6, 24, v{i}",
                    "v_and_b32_e32 v6, 0x80, v6",
                    "v_or_b32_e32 v6, 0x7e, v6",
                    f"v_cmp_class_f32_e64 vcc_lo, v{i}, 0x204",
                    "v_cndmask_b32_e32 v4, v5, v6, vcc_lo",
                    f"v_cmp_o_f32_e32 vcc_lo, v{i}, v{i}",
                    f"v_cndmask_b32_e32 v{i}, 0x7f, v4, vcc_lo",
                ]
            )
        ops.extend(
            [
                "v_lshlrev_b16 v3.l, 8, v3.l",
                "v_bitop3_b16 v2.l, v2.l, v3.l, 0xff bitop3:0xec",
                "v_lshlrev_b16 v1.l, 8, v1.l",
                "v_dual_add_nc_u32 v4, v6, v5 :: v_dual_lshlrev_b32 v3, 16, v2",
                "v_mov_b16_e32 v1.h, v2.l",
                "v_dual_add_nc_u32 v4, v6, v5 :: v_dual_lshrrev_b32 v3, 24, v3",
                "v_bitop3_b16 v0.l, v0.l, v1.l, 0xff bitop3:0xec",
                "v_lshrrev_b32_e32 v1, 8, v1",
                "s_set_pc_i64 s[30:31]",
            ]
        )
        self.assertEqual(verifier.fp8_infinity(ir, ops)[-1][3], 0x7E)
        for i, old, new in [
            (21, "v3", "v2"),
            (29, "0xec", "0xe0"),
            (32, "v2.l", "v0.l"),
            (33, "24", "16"),
        ]:
            with self.assertRaises(ValueError):
                verifier.fp8_infinity(
                    ir, ops[:i] + [ops[i].replace(old, new)] + ops[i + 1 :]
                )

    def test_fp8_hardware_output(self):
        text = """; RUN: llc -mtriple=amdgpu13.10 < %s | FileCheck %s
define i8 @f(float %x) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 1
; CHECK-NEXT: v_cvt_pk_fp8_f32 v0, v0, v0
; CHECK-NEXT: s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 0
; CHECK-NEXT: s_set_pc_i64 s[30:31]
%r = call i8 @llvm.convert.to.arbitrary.fp.i8.f32(float %x, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true)
ret i8 %r
}
"""
        asm = """f: ; @f
  s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 1
  v_cvt_pk_fp8_f32 v0, v0, v0
  s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 0
  s_set_pc_i64 s[30:31]
.Lfunc_end0:
"""
        target = '.amdgcn_target "amdgpu13.10-amd-amdhsa-unknown-gfx1310"\n'
        hsa = text.replace("13.10", "13.10-amd-amdhsa")

        def check(source, output):
            (row,) = verifier.cases("", source, lambda _: [output])
            return row[3]

        isa = '.amd_amdgpu_isa\t"amdgpu13.10-unknown-unknown-unknown-gfx1310"\n'
        self.assertIsNone(check(text, asm))
        self.assertIsNone(check(text, isa.replace("gfx1310", "gfx1250") + asm))
        self.assertIsNone(check(text, isa + isa + asm))
        self.assertIsNone(check(hsa, target + isa + asm))
        self.assertIsNotNone(check(hsa, target + asm))
        self.assertIsNotNone(check(hsa, target.replace(" ", "\t") + asm))
        self.assertIsNone(check(text, target + asm))
        self.assertIsNone(check(text, target.replace(" ", "\t") + asm))
        self.assertIsNone(check(hsa, target + target.replace(" ", "\t") + asm))
        self.assertIsNone(check(hsa, target.replace("gfx1310", "gfx1250") + asm))
        asm = isa + asm
        self.assertIsNotNone(check(text, asm))
        self.assertIsNone(check(text, asm.replace("f:", "f: v_mov_b32_e32 v0, 0")))
        self.assertIsNone(check(text, asm.replace("v0, v0", "v1, v0")))
        self.assertIsNone(check(text, asm.replace("1), 0", "1), 1")))
        self.assertIsNone(check(text, asm + asm))
        self.assertIsNone(check(text.replace("-NEXT", ""), asm))

        bf = text.replace("Float8E4M3FN", "Float8E5M2").replace("_fp8_", "_bf8_")
        emitted = asm.replace("_fp8_", "_bf8_")
        pack, diagnostic = verifier.cases("", bf, lambda _: [emitted])
        self.assertEqual(diagnostic[2], "bf8_snan")
        totals = Counter({("fp8", "PROVED"): 1, ("bf8_snan", "UNKNOWN"): 1})
        draft = verifier.render_comment(
            ROOT / "docs/PR-comment-template.md", "a" * 40, "b" * 40, totals, "c" * 40
        )
        self.assertIn("cannot establish hardware signaling NaN preservation", draft)
        self.assertIsNone(check(bf, asm))
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            verifier, "prepare_model", return_value=ROOT
        ):
            proofs = {pack[3][-1]: "case1", diagnostic[3][-1]: "case2"}
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "UNKNOWN"},
            )
            with patch.object(verifier, "check", return_value={}):
                self.assertEqual(verifier.verify(Path(tmp), proofs), {})

    def test_fp8_bytes(self):
        ir = """define <2 x i8> @f(<2 x half> %x) {
%r = call <2 x i8> @llvm.convert.to.arbitrary.fp.v2i8.v2f16(<2 x half> %x, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true)
ret <2 x i8> %r
}""".splitlines()
        mode = "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), "
        ops = [
            mode + "1",
            "v_cvt_pk_fp8_f16_e64 v0, v0",
            "v_lshrrev_b16 v1, 8, v0",
            mode + "0",
            "s_set_pc_i64 s[30:31]",
        ]
        for i, bad in [
            (1, "v_cvt_pk_bf8_f16_e64 v0, v0"),
            (2, "v_lshrrev_b16 v1, 7, v0"),
            (3, mode + "1"),
        ]:
            with self.assertRaises(ValueError):
                verifier.saturated_pack(ir, ops[:i] + [bad] + ops[i + 1 :])
        fp = verifier.saturated_pack(ir, ops)[-1]
        bf = verifier.saturated_pack(
            [x.replace("Float8E4M3FN", "Float8E5M2") for x in ir],
            [x.replace("_fp8_", "_bf8_") for x in ops],
        )[-1]
        self.assertIn("Half.f16ToF32", fp[1][0])
        self.assertIn("convert8 true", bf[1][0])
        self.check_proofs(
            [fp, bf],
            [(32, fp[1], fp[2][::-1], "fp8"), (32, fp[1], bf[2], "fp8")],
        )

    def test_mode_fields(self):
        mode = "s_setreg_imm32_b32 hwreg(HW_REG_MODE, "
        prefix = [mode + "1, 4), 14"]
        low = [mode + "2, 1), " + bit for bit in ("1", "0")]
        # The wider write sets both rounding bits. Rewriting the low bit
        # must preserve the high bit, even when other fields overlap.
        set_low, clear_low = [
            verifier.mode_change(prefix, [op], [])[-1] for op in low
        ]
        dynamic = "S_SETREG_B32 $sgpr0, 1473, implicit-def $mode, implicit $mode"
        cvt = "$vgpr4 = V_CVT_PK_FP8_F32_fake16_e64 0, $vgpr0, 0, $vgpr1, undef $vgpr4, 0, implicit $mode, implicit $exec"
        src = [dynamic, cvt, "S_ENDPGM 0"]
        self.check_proofs(
            [set_low, verifier.mode_paths(src, src)], [clear_low]
        )

    def test_mir_overflow_output(self):
        run = "# RUN: llc -mtriple=amdgpu13.10 -passes=si-mode-register %s -o - | FileCheck %s\n"
        on = "S_SETREG_IMM32_B32 1, 1473, implicit-def $mode, implicit $mode"
        cvt = "$vgpr4 = V_CVT_PK_FP8_F32_fake16_e64 0, $vgpr0, 0, $vgpr1, undef $vgpr4, 0, implicit $mode, implicit $exec"
        doc = f"""---
name: f
body: |
  bb.0:
    liveins: $vgpr0, $vgpr1
    ; CHECK-LABEL: name: f
    ; CHECK: liveins: $vgpr0, $vgpr1
    ; CHECK-NEXT: {{{{  $}}}}
    ; CHECK-NEXT: {on}
    ; CHECK-NEXT: {cvt}
    ; CHECK-NEXT: S_ENDPGM 0
    {cvt.replace("_fake16", "_sat_fake16")}
    S_ENDPGM 0
...
"""
        output = '  target triple = "amdgpu13.10"\n' + doc.replace("_sat_", "_")
        output = output.replace("    " + cvt, "    " + on + "\n    " + cvt)

        def emitted(body):
            (row,) = verifier.mir_cases("", run + doc, lambda _: [body])
            return row[3]

        self.assertIsNotNone(emitted(output))
        self.assertIsNone(emitted(output.replace("1, 1473", "0, 1473")))
        self.assertIsNone(emitted(output.replace("S_ENDPGM 0", "S_NOP 0\n    S_ENDPGM 0")))

    def test_conversion_mode(self):
        cvt = "$vgpr4 = V_CVT_PK_FP8_F32_sat_fake16_e64 0, $vgpr0, 0, $vgpr1, undef $vgpr4, 0, implicit $mode, implicit $exec"
        real = cvt.replace("_sat_", "_")
        ret = "S_SETPC_B64_return $sgpr30_sgpr31, implicit $vgpr4"
        on = "S_SETREG_IMM32_B32 1, 1473, implicit-def $mode, implicit $mode"
        off = on.replace("1, 1473", "0, 1473")

        def trace(ops):
            return verifier.mode_paths(["bb.0:", cvt, ret], ops)

        with self.assertRaisesRegex(ValueError, "operands"):
            trace([on, real.replace("$vgpr0", "$vgpr1"), off, ret])
        mixed = [on, real, cvt, ret]
        changed = [on, off, real, on, real, ret]
        with self.assertRaisesRegex(ValueError, "mixed builtin"):
            verifier.mode_paths(mixed[1:], changed)
        with self.assertRaisesRegex(ValueError, "operands"):
            verifier.mode_paths(mixed, changed[:2] + [real.replace("$vgpr0", "$vgpr1")] + changed[3:])
        witness = verifier.mode_paths(mixed, changed)
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            verifier, "prepare_model", return_value=ROOT
        ):
            self.assertEqual(verifier.verify(Path(tmp), {witness: "case1"}), {"case1": "MISMATCH"})
        self.check_proofs(
            [trace([on, real, off, ret]), verifier.mode_paths(mixed, [on, real, real, ret])],
            [trace([real, off, ret]), trace([on, real, ret]),
             verifier.mode_paths(mixed, [on, off, real, real, ret])],
        )

    def test_fp8_multiply(self):
        ir = """define <2 x i8> @f(<2 x float> %a, float %b) {
%x = call <2 x i8> @llvm.convert.to.arbitrary.fp.v2i8.v2f32(<2 x float> %a, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true)
%bits = bitcast <2 x i8> %x to i16
%f = uitofp i16 %bits to float
%m = fmul float %b, %f
%y = call i8 @llvm.convert.to.arbitrary.fp.i8.f32(float %m, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true)
%r = insertelement <2 x i8> %x, i8 %y, i64 1
ret <2 x i8> %r
}"""
        single = """v_lshrrev_b32_e32 v4, 24, v1
v_and_b32_e32 v4, 0x80, v4
v_or_b32_e32 v7, 0x7e, v4
v_cmp_class_f32_e64 vcc_lo, v1, 0x204
v_cndmask_b32_e32 v3, v3, v7, vcc_lo
v_cmp_o_f32_e32 vcc_lo, v1, v1
v_cndmask_b32_e32 v1, 0x7f, v3, vcc_lo
"""
        asm = single.replace("v1", "v0") + single + """v_lshlrev_b16 v1.l, 8, v1.l
v_bitop3_b16 v0.l, v0.l, v1.l, 0xff bitop3:0xec
v_cvt_u32_u16_e32 v1, v0.l
v_cvt_f32_u32_e32 v1, v1
v_mul_f32_e32 v1, v2, v1
""" + single + "s_set_pc_i64 s[30:31]"

        def extract(text):
            return verifier.fp8_multiply(ir.splitlines(), text.splitlines())[-1]

        self.check_proofs([extract(asm)], [])
        for a, b in [
            ("v1.l, 8", "v1.l, 7"),
            ("v2, v1", "v3, v1"),
            ("0x7e", "0x7d"),
            ("s_set_pc", "v_and_b32_e32 v0, 0, v0\ns_set_pc"),
            ("24, v1", "24, v0"),
        ]:
            with self.assertRaises(ValueError):
                extract(asm.replace(a, b, 1))
        with self.assertRaises(ValueError):
            verifier.fp8_multiply(ir.replace("i64 1", "i64 0").splitlines(), asm.splitlines())

        hardware = """s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 1
v_cvt_pk_fp8_f32 v0, v0, v1
v_and_b32_e32 v1, 0xffff, v0
s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 0
v_cvt_f32_u32_e32 v1, v1
v_mul_f32_e32 v1, v2, v1
s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 1
v_cvt_pk_fp8_f32 v1, v1, v1
s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 0
s_set_pc_i64 s[30:31]"""
        self.check_proofs([verifier.fp8_product(ir.splitlines(), hardware.splitlines())[-1]], [])
        for old, new in [
            ("0xffff", "0xff"),
            ("v2, v1", "v0, v1"),
            ("v1, v1, v1", "v0, v1, v1"),
            ("1), 0", "1), 1"),
        ]:
            with self.assertRaises(ValueError):
                verifier.fp8_product(ir.splitlines(), hardware.replace(old, new, 1).splitlines())
        with self.assertRaises(ValueError):
            verifier.fp8_product(ir.replace("i64 1", "i64 0").splitlines(), hardware.splitlines())

    def test_fp8_call(self):
        ir = """define void @f(float %x) {
%r = call i8 @llvm.convert.to.arbitrary.fp.i8.f32(float %x, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true)
%ext = zext i8 %r to i32
call void @use(i32 %ext)
ret void
}""".splitlines()
        asm = """s_wait_loadcnt_dscnt 0x0
s_wait_kmcnt 0x0
s_mov_b32 s0, s33
s_mov_b32 s33, s32
s_or_saveexec_b32 s1, -1
scratch_store_b32 off, v40, s33 nv
s_wait_xcnt 0x0
s_mov_b32 exec_lo, s1
v_writelane_b32 v40, s0, 2
v_writelane_b32 v40, s30, 0
s_add_co_i32 s32, s32, 16
v_writelane_b32 v40, s31, 1
v_lshrrev_b32_e32 v4, 24, v0
v_and_b32_e32 v4, 0x80, v4
v_or_b32_e32 v7, 0x7e, v4
s_get_pc_i64 s[0:1]
s_add_nc_u64 s[0:1], s[0:1], use@gotpcrel+4
s_load_b64 s[0:1], s[0:1], 0x0 nv
v_cmp_class_f32_e64 vcc_lo, v0, 0x204
v_cndmask_b32_e32 v1, v1, v7, vcc_lo
v_cmp_o_f32_e32 vcc_lo, v0, v0
v_cndmask_b32_e32 v0, 0x7f, v1, vcc_lo
v_and_b32_e32 v0, 0xff, v0
s_wait_kmcnt 0x0
s_swap_pc_i64 s[30:31], s[0:1]
s_set_pc_i64 s[30:31]"""
        self.check_proofs([verifier.fp8_call(ir, asm.splitlines())[-1]], [])
        for old, new in [
            ("use@", "other@"),
            ("0xff", "0xffff"),
            ("s_wait_kmcnt 0x0\ns_swap", "s_swap"),
            ("v1, v7", "v1, v4"),
            ("v_cmp_class", "s_mov_b32 s0, 0\nv_cmp_class"),
        ]:
            with self.assertRaises(ValueError):
                verifier.fp8_call(ir, asm.replace(old, new).splitlines())

        hardware = """s_wait_loadcnt_dscnt 0x0
s_wait_expcnt 0x0
s_wait_samplecnt 0x0
s_wait_kmcnt 0x0
s_mov_b32 s0, s33
s_mov_b32 s33, s32
s_or_saveexec_b32 s1, -1
scratch_store_b32 off, v40, s33 nv
s_mov_b32 exec_lo, s1
v_writelane_b32 v40, s0, 2
v_writelane_b32 v40, s30, 0
s_add_co_i32 s32, s32, 16
v_writelane_b32 v40, s31, 1
s_get_pc_i64 s[0:1]
s_add_nc_u64 s[0:1], s[0:1], use@gotpcrel+4
s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 1
v_cvt_pk_fp8_f32 v0, v0, v0
s_load_b64 s[0:1], s[0:1], 0x0 nv
v_and_b32_e32 v0, 0xff, v0
s_wait_kmcnt 0x0
s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 0
s_swap_pc_i64 s[30:31], s[0:1]
s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), 0
s_set_pc_i64 s[30:31]"""
        self.check_proofs([verifier.fp8_call(ir, hardware.splitlines(), gfx13=True)[-1]], [])
        for old, new in [
            ("use@", "other@"),
            ("0xff", "0xffff"),
            ("s_wait_kmcnt 0x0\ns_setreg", "s_setreg"),
            ("v0, v0, v0", "v0, v1, v0"),
            ("1), 1", "1), 0"),
            ("s_swap_pc_i64 s[30:31], s[0:1]", "s_swap_pc_i64 s[30:31], s[2:3]"),
        ]:
            with self.assertRaises(ValueError):
                verifier.fp8_call(ir, hardware.replace(old, new).splitlines(), gfx13=True)

    def test_call_mode(self):
        ir = """define void @f(float %x) {
%r = call i8 @llvm.convert.to.arbitrary.fp.i8.f32(float %x, metadata !"Float8E4M3FN", metadata !"round.tonearest", i1 true)
%ext = zext i8 %r to i32
call void @use(i32 %ext)
ret void
}""".splitlines()
        mode = "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 23, 1), "
        call = "s_swap_pc_i64 s[30:31], s[0:1]"

        def trace(middle):
            ops = (
                [mode + "1", "v_cvt_pk_fp8_f32 v0, v0, v0"]
                + middle
                + ["s_set_pc_i64 s[30:31]"]
            )
            return verifier.overflow_mode(ir, ops)[-1]

        # A call requires a clear bit and may leave either value on return.
        off = mode + "0"
        self.check_proofs(
            [trace([off, call, off])], [trace([call, off]), trace([off, call])]
        )

    def test_legacy_magnitude(self):
        a = ["v_mul_legacy_f32_e32 v0, v0, v1", "v_sub_f32_e64 v0, |v0|, v2"]
        b = ["v_mul_legacy_f32_e64 v0, |v0|, |v1|", "v_sub_f32_e32 v0, v0, v2"]
        with self.assertRaises(ValueError):
            verifier.compare_slices(a, [b[0].replace("|v0|", "v0"), b[1]])
        ir = """define float @f(float %a, float %b, float %c) {
%m = call contract float @llvm.amdgcn.fmul.legacy(float %a, float %b)
%abs = call float @llvm.fabs.f32(float %m)
%r = fadd contract float %abs, %c
ret float %r
}""".splitlines()

        def mad(x):
            return verifier.contracted_fma(
                ir, [f"v_mad_legacy_f32 v0, {x}, |v1|, v2", "s_setpc_b64 s[30:31]"]
            )[-1]

        self.check_proofs(
            [verifier.compare_slices(a, b)[1][-1], mad("|v0|")], [mad("-|v0|")]
        )

    def test_active_labels(self):
        text = fixture("s_endpgm") + "\n; UNUSED-LABEL: other:\n"
        verifier.parse(text)
        with self.assertRaises(ValueError):
            verifier.parse(text.replace("UNUSED", "CHECK"))
        with self.assertRaises(ValueError):
            verifier.parse(text.replace("UNUSED", "; CHECK"))

    def test_mir_rounding(self):
        run = "# RUN: llc -mtriple=amdgpu9.00 -passes=si-mode-register %s -o - | FileCheck %s\n"
        doc = """---
# CHECK-LABEL: name: f
# CHECK-LABEL: bb.0:
# CHECK: S_SETREG_IMM32_B32 3, 2305
# CHECK-NOT: S_SETREG_IMM32_B32
# CHECK: S_ENDPGM
name: f
body: |
  bb.0:
    liveins: $vgpr1_vgpr2
    S_SETREG_IMM32_B32 3, 2305, implicit-def $mode, implicit $mode
    $vgpr1_vgpr2 = V_FRACT_F64_e32 killed $vgpr1_vgpr2, implicit $mode, implicit $exec
    S_ENDPGM 0
...
"""

        def extract(body):
            (case,) = verifier.mir_cases(run, run + body)
            return case[3]

        runs = run + run.replace("-passes=", "-run-pass ")
        output = '  target triple = "amdgpu9.00"\n' + doc

        def emitted(second):
            (row,) = verifier.mir_cases(runs, runs + doc, lambda n: [{1: output, 2: second}[n]])
            return row[3]

        self.assertEqual(emitted(output)[-1], extract(doc)[-1])
        self.assertIsNone(emitted(output.replace("killed $vgpr1_vgpr2", "$vgpr3_vgpr4")))
        with self.assertRaisesRegex(ValueError, "MIR target"):
            emitted(output.replace("amdgpu9.00", "amdgpu13.10"))
        with self.assertRaisesRegex(ValueError, "different MIR functions"):
            emitted(output.replace("name: f", "name: g"))
        self.assertIsNone(extract(doc.replace("CHECK-NOT", "CHECK")))
        self.assertIsNone(extract(doc.replace("2305", "2177", 1)))
        self.check_proofs(
            [extract(doc)[-1]], [extract(doc.replace("2305", "2177"))[-1]]
        )

    def test_mir_rounding_loop(self):
        text = """# RUN: llc -mtriple=amdgpu9.00 -passes=si-mode-register  %s -o - | FileCheck %s
---
# CHECK-LABEL: name: loop
# CHECK: S_SETREG_IMM32_B32 3, 2305
# CHECK-NEXT: S_SETREG_IMM32_B32 0, 2177
# CHECK-NEXT: V_FRACT_F64
# CHECK-NEXT: S_SETREG_IMM32_B32 3, 2177
# CHECK-NEXT: V_INTERP_P1LL_F16
name: loop
body: |
  bb.0:
    liveins: $vgpr0, $vgpr1_vgpr2
    S_SETREG_IMM32_B32 3, 2305, implicit-def $mode, implicit $mode
    $vgpr1_vgpr2 = V_FRACT_F64_e32 $vgpr1_vgpr2, implicit $mode, implicit $exec
    $vgpr3 = V_INTERP_P1LL_F16 0, $vgpr0, 2, 1, 0, 0, 0, implicit $mode, implicit $m0, implicit $exec
    S_BRANCH %bb.0
...
"""

        def extract(after):
            (row,) = verifier.mir_cases(text.split("---")[0], after)
            return row[3]

        output = '  target triple = "amdgpu9.00"\n---' + text.split("---")[1]
        output = output.replace("bb.0:", "bb.0:\n    successors: %bb.0(0x80000000)")
        for op, bits in (("$vgpr1_vgpr2 =", 0), ("$vgpr3 =", 3)):
            output = output.replace(
                op, f"S_SETREG_IMM32_B32 {bits}, 2177, implicit-def $mode, implicit $mode\n    " + op
            )

        def emitted(body, src=text):
            (row,) = verifier.mir_cases(text.split("---")[0], src, lambda _: [body])
            return row[3]

        def without_denorm(src):
            return "".join(
                line for line in src.splitlines(keepends=True) if "3, 2305" not in line
            ).replace("# CHECK-NEXT:", "# CHECK:", 1)

        entry = without_denorm(text)
        actual = without_denorm(output)
        self.assertEqual(emitted(actual, entry)[-1], extract(entry)[-1])
        self.assertIsNone(
            emitted(
                actual.replace(
                    "S_SETREG_IMM32_B32 0, 2177, implicit-def $mode, implicit $mode", ""
                ),
                entry,
            )
        )
        self.assertIsNone(emitted(actual.replace("$vgpr0, 2", "$vgpr0, 3"), entry))
        self.assertIsNone(extract(entry.replace("0, 2177", "0, 2305")))
        self.assertEqual(emitted(output)[-1], extract(text)[-1])
        self.assertIsNone(emitted(output.replace("0, 2177", "3, 2177")))
        self.assertIsNone(emitted(output.replace("S_BRANCH %bb.0", "S_ENDPGM 0")))
        for old, bad in (
            ("V_FRACT_F64", "V_FRACT_F32"),
            ("S_BRANCH %bb.0", "S_BRANCH %bb.1"),
            ("CHECK-NEXT: V_INTERP", "CHECK: V_INTERP"),
        ):
            self.assertIsNone(extract(text.replace(old, bad)))
        self.check_proofs(
            [extract(text)[-1], extract(entry)[-1]],
            [
                extract(entry.replace("0, 2177", "3, 2177"))[-1],
                extract(text.replace("# CHECK-NEXT: S_SETREG_IMM32_B32 0, 2177\n", ""))[-1],
                extract(text.replace("3, 2177", "3, 2305"))[-1],
            ],
        )

    def test_mir_rounding_after_saturation(self):
        write = "S_SETREG_IMM32_B32 {}, 1473, implicit-def $mode, implicit $mode"
        raw = """bb.0:
liveins: $vgpr0, $vgpr1, $vgpr2, $vgpr3, $sgpr30_sgpr31
$vgpr6 = V_CVT_PK_FP8_F32_sat_fake16_e64 0, $vgpr0, 0, $vgpr1, undef $vgpr6, 0, implicit $mode, implicit $exec
$vgpr4 = V_MUL_F32_e32 $vgpr0, $vgpr1, implicit $mode, implicit $exec
$vgpr0_vgpr1 = V_ADD_F64_pseudo_e64 0, $vgpr0_vgpr1, 0, $vgpr2_vgpr3, 0, 0, implicit $mode, implicit $exec
S_SETPC_B64_return $sgpr30_sgpr31, implicit $vgpr4, implicit $vgpr0_vgpr1, implicit $vgpr6""".splitlines()
        dst = [write.format(1), raw[2].replace("_sat_", "_"), write.format(0), *raw[3:]]

        def extract(ops):
            checks = [("", raw[1]), ("-NEXT", "{{  $}}")] + [
                ("-NEXT", op) for op in ops
            ]
            return verifier.mir_round(raw, checks, ops)

        with self.assertRaises(ValueError):
            extract(dst[:-1])
        self.check_proofs(
            [extract(dst)],
            [
                extract(dst[:2] + dst[3:]),
                extract(dst[:3] + [write.format(1).replace("1473", "2177")] + dst[3:]),
            ],
        )

    def test_mir_half(self):
        text = """# RUN: llc -mtriple=amdgpu6.00-mesa-mesa3d -run-pass=legalizer %s -o - | FileCheck -check-prefix=SI %s
# RUN: llc -mtriple=amdgpu8.03-mesa-mesa3d -run-pass=legalizer %s -o - | FileCheck -check-prefix=VI %s
---
name: f
body: |
  bb.0:
    liveins: $vgpr0
    ; SI-LABEL: name: f
    ; SI: liveins: $vgpr0
    ; VI-LABEL: name: f
    ; VI: liveins: $vgpr0
    ; VI-NEXT: {{  $}}
    ; VI-NEXT: [[A:%[0-9]+]]:_(i32) = COPY $vgpr0
    ; VI-NEXT: [[B:%[0-9]+]]:_(f16) = G_TRUNC [[A]](i32)
    ; VI-NEXT: [[C:%[0-9]+]]:_(i16) = G_FPTOUI [[B]](f16)
    ; VI-NEXT: [[D:%[0-9]+]]:_(i32) = G_ANYEXT [[C]](i16)
    ; VI-NEXT: $vgpr0 = COPY [[D]](i32)
    %0:_(i32) = COPY $vgpr0
    %1:_(f16) = G_TRUNC %0
    %2:_(i9) = G_FPTOUI %1
    %3:_(i32) = G_ANYEXT %2
    $vgpr0 = COPY %3
...
"""
        before = text.replace("G_ANYEXT [[C]](i16)", "G_ANYEXT [[C]](i8)")

        def extract(after):
            (case,) = verifier.mir_cases(before, after)
            return case[3]

        self.assertIsNone(
            extract(text.replace("SI: liveins: $vgpr0", "SI: liveins: $vgpr1"))
        )
        self.assertIsNone(extract(text.replace("G_FPTOUI", "G_FPTOSI", 1)))
        self.assertIsNone(extract(text.replace("[[C]]", "[[B]]")))
        output = """  target triple = "amdgpu8.03-mesa-mesa3d"
---
name: f
body: |
  bb.0:
    liveins: $vgpr0
    %0:_(i32) = COPY $vgpr0
    %1:_(f16) = G_TRUNC %0(i32)
    %4:_(i16) = G_FPTOUI %1(f16)
    %3:_(i32) = G_ANYEXT %4(i16)
    $vgpr0 = COPY %3(i32)
...
"""

        def emitted(body):
            (row,) = verifier.mir_cases(before, text, lambda line: {2: [body]}[line])
            return row[3]

        self.assertEqual(emitted(output), extract(text))
        for bad in ("%1", "%2", "%3"):
            self.assertIsNone(emitted(output.replace("G_ANYEXT %4", "G_ANYEXT " + bad)))
        self.assertIsNone(emitted(output.replace("%4:", "%1:")))
        with self.assertRaisesRegex(ValueError, "target"):
            emitted(output.replace("8.03", "6.00"))
        pair = extract(text)[-1]
        self.assertIn("high ++", pair[2])
        self.check_proofs(
            [pair],
            [
                (
                    pair[0],
                    pair[1],
                    pair[2].replace("toIntRtz x", "toIntRtz x + 1"),
                    *pair[3:],
                )
            ],
        )

    def test_mir_int_to_half(self):
        src = """%0:_(s32) = COPY $vgpr0
%1:_(s8) = G_TRUNC %0
%2:_(f16) = G_UITOFP %1
%3:_(s32) = G_ANYEXT %2
$vgpr0 = COPY %3""".splitlines()
        dst = """%0:_(s32) = COPY $vgpr0
%1:_(s16) = G_TRUNC %0(s32)
%2:_(s16) = G_CONSTANT i16 255
%3:_(s16) = G_AND %1, %2
%4:_(f16) = G_UITOFP %3(s16)
%5:_(s32) = G_ANYEXT %4(f16)
$vgpr0 = COPY %5(s32)""".splitlines()
        with self.assertRaises(ValueError):
            verifier.mir_half(src, [x.replace("255", "127") for x in dst])
        self.check_proofs([verifier.mir_half(src, dst)], [])

    def test_mir_range(self):
        before = """---
name: last_bit
body: |
    %1:_(s32) = G_CONSTANT i32 63
    %2:_(s32) = G_CONSTANT i32 1
    %3:_(s64) = G_UBFX %0, %1(s32), %2
...
"""
        after = before.replace("i32 1", "i32 8")
        self.assertEqual(list(verifier.mir_range_errors("", before)), [])
        self.assertEqual(list(verifier.mir_range_errors(after, after)), [])
        self.assertEqual(
            list(verifier.mir_range_errors(before, after)),
            ["last_bit: G_UBFX offset=63 width=8 out of range for s64"],
        )

    def test_dataflow(self):
        a = ["global_load_ushort v1, v0, s[2:3]", "v_and_b32_e32 v2, 0xffff, v1"]
        b = ["global_load_ushort v2, v0, s[2:3]"]
        use = ["global_store_b64 v0, v[2:3], s[4:5]"]
        self.assertEqual(verifier.load_results([], a, b, use)[2], "v2")
        for new in (
            b * 2,
            [b[0] + " offset:2"],
            [b[0].replace("ushort", "ubyte")],
            ["s_mov_b32 s2, 1"] + b,
        ):
            with self.assertRaises(ValueError):
                verifier.load_results([], a, new, use)
        with self.assertRaises(ValueError):
            verifier.load_results([], a, b, ["v_mov_b32_e32 v2, 0"] + use)

    def test_odd_bfloat(self):
        ir = [
            "define <3 x bfloat> @f(<3 x float> %a) {",
            "%b = fptrunc <3 x float> %a to <3 x bfloat>",
            "ret <3 x bfloat> %b",
            "}",
        ]
        ops = [
            "v_cvt_pk_bf16_f32 v0, v0, v1",
            "v_cvt_pk_bf16_f32 v1, v2, s0",
            "s_setpc_b64 s[30:31]",
        ]
        _, ref, data = verifier.packed_bfloat(ir, ops)[-1]
        self.assertEqual(ref[-1], data[-1])
        with self.assertRaises(ValueError):
            verifier.packed_bfloat(ir, [ops[0].replace("v1", "s0")] + ops[1:])

    def test_mir_field_domain(self):
        def field(offset, width=8):
            return [
                "%0:_(i64) = COPY $vgpr0_vgpr1",
                f"%1:_(i32) = G_CONSTANT i32 {offset}",
                f"%2:_(i32) = G_CONSTANT i32 {width}",
                "%3:_(i64) = G_SBFX %0, %1(i32), %2",
                "$vgpr0_vgpr1 = COPY %3(i64)",
            ]

        with self.assertRaisesRegex(ValueError, "changed field"):
            verifier.mir_field(field(72), field(8, 7), diagnose=True)
        proofs = {
            verifier.mir_field(field(src), field(dst), diagnose=True): f"case{i}"
            for i, (src, dst) in enumerate([(72, 8), (63, 63), (72, 9), (56, 56)], 1)
        }
        for bits in (32, 64):
            reg = "$vgpr0" if bits == 32 else "$vgpr0_vgpr1"
            src = [
                f"%0:_(i{bits}) = COPY {reg}",
                f"%1:_(i32) = G_CONSTANT i32 {bits}",
                "%2:_(i32) = G_CONSTANT i32 8",
                f"%3:_(i{bits}) = G_UBFX %0, %1(i32), %2",
                f"{reg} = COPY %3(i{bits})",
            ]
            dst = [
                src[0],
                f"%1:_(i{bits}) = G_CONSTANT i{bits} 255",
                f"%3:_(i{bits}) = G_AND %0, %1",
                src[-1],
            ]
            pair = verifier.mir_field(src, dst, diagnose=True)
            self.assertEqual(pair, ("field_domain", bits, bits, 8, 0))
            proofs[pair] = f"case{bits}"
            with self.assertRaisesRegex(ValueError, "out of range"):
                verifier.mir_field(src, dst)
            for mask in (0, 127, 254):
                bad = dst.copy()
                bad[1] = bad[1].replace("255", str(mask))
                with self.assertRaises(ValueError):
                    verifier.mir_field(src, bad, diagnose=True)
        with self.assertRaisesRegex(ValueError, "changed field"):
            verifier.mir_field(field(64), dst, diagnose=True)
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(
                verifier,
                "prepare_model",
                return_value=ROOT,
            ),
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {
                    "case1": "UNKNOWN",
                    "case2": "UNKNOWN",
                    "case32": "UNKNOWN",
                    "case64": "UNKNOWN",
                },
            )

    def test_mir_field(self):
        ops = [
            "%0:_(i32) = COPY $vgpr0",
            "%1:_(i32) = G_CONSTANT i32 31",
            "%2:_(i32) = G_CONSTANT i32 1",
            "%3:_(i32) = G_UBFX %0, %1(i32), %2",
            "$vgpr0 = COPY %3(i32)",
        ]
        verifier.mir_field(ops, ops)
        dynamic = ops.copy()
        dynamic[1] = "%1:_(i32) = COPY $vgpr1"
        pair = verifier.mir_field(dynamic, dynamic)
        self.assertIn("v1.toNat + 1 ≤ 32", verifier.theorem("case1", pair))
        with self.assertRaisesRegex(ValueError, "domain"):
            verifier.mir_field(ops, dynamic)
        for i, wrong in [(1, "32"), (2, "0"), (2, "2")]:
            bad = ops.copy()
            bad[i] = bad[i].rsplit(" ", 1)[0] + " " + wrong
            for src, dst in [(ops, bad), (bad, ops)]:
                with self.assertRaisesRegex(ValueError, "out of range"):
                    verifier.mir_field(src, dst)
        with self.assertRaisesRegex(ValueError, "undefined"):
            verifier.mir_operations(["$vgpr0 = COPY [[UNBOUND]](i32)"])

    def test_mir_field_mask64(self):
        src = [
            "%0:_(i64) = COPY $vgpr0_vgpr1",
            "%1:_(i32) = G_CONSTANT i32 0",
            "%2:_(i32) = G_CONSTANT i32 8",
            "%3:_(i64) = G_UBFX %0, %1(i32), %2",
            "$vgpr0_vgpr1 = COPY %3(s64)",
        ]
        dst = [
            src[0],
            "%1:_(s64) = G_CONSTANT i64 255",
            "%3:_(s64) = G_AND %0, %1",
            src[-1],
        ]
        pair = verifier.mir_field(src, dst)
        self.assertEqual(pair[2], "(v0 &&& 255#64)")
        for wrong in ("i32 255", "i64 18446744073709551616"):
            with self.assertRaises(ValueError):
                verifier.mir_field(
                    src, [dst[0], f"%1:_(i64) = G_CONSTANT {wrong}", *dst[2:]]
                )
        for i in (1, 2):
            bad = src.copy()
            bad[i] = bad[i].replace("i32", "i64")
            with self.assertRaisesRegex(ValueError, "count width"):
                verifier.mir_field(bad, dst)
        with self.assertRaisesRegex(ValueError, "bad field mask"):
            verifier.mir_field(
                src, [dst[0], src[2], dst[2].replace("%1", "%2"), dst[-1]]
            )
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(verifier, "prepare_model", return_value=ROOT),
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), {pair: "case1"}), {"case1": "PROVED"}
            )

    def test_mir_field_output(self):
        runs = "".join(
            f"# RUN: llc -mtriple=amdgpu{gpu}-amd-amdhsa -run-pass=amdgpu-postlegalizer-combiner %s -o - | FileCheck --check-prefix=GCN %s\n"
            for gpu in ("9.00", "10.10")
        )
        body = """---
name: f
body: |
  bb.0.entry:
    liveins: $vgpr0
    ; GCN-LABEL: name: f
    ; GCN: liveins: $vgpr0
    ; GCN-NEXT: {{  $}}
    ; GCN-NEXT: [[X:%[0-9]+]]:_(i32) = COPY $vgpr0
    ; GCN-NEXT: $vgpr0 = COPY [[X]](i32)
    %0:_(i32) = COPY $vgpr0
    %1:_(i32) = G_CONSTANT i32 0
    %2:_(i32) = G_CONSTANT i32 32
    %3:_(i32) = G_UBFX %0, %1(i32), %2
    $vgpr0 = COPY %3(i32)
...
"""
        first = """  target triple = "amdgpu9.00-amd-amdhsa"
---
name: f
body: |
  bb.0.entry:
    liveins: $vgpr0
    %3:_(i32) = COPY $vgpr0
    $vgpr0 = COPY %3(i32)
...
"""
        second = first.replace("9.00", "10.10")

        def emitted(other):
            (row,) = verifier.mir_cases(
                runs, runs + body, lambda n: [first if n == 1 else other]
            )
            return row[3]

        self.assertIsNotNone(emitted(second))
        self.assertIsNone(emitted(second.replace("COPY $vgpr0", "COPY $vgpr1")))
        self.assertIsNone(emitted(second.replace("...", "    S_ENDPGM 0\n...")))
        with self.assertRaisesRegex(ValueError, "target"):
            emitted(first)

    def test_scalar_width_wrap(self):
        # InstCombine masks the intrinsic width. A direct scalar descriptor
        # retains bit 5, so the same input word gives two distinct answers.
        (ref,) = verifier.bfe("u", 32, "0x08000000", "123", "32", True)
        (actual,) = verifier.outputs(
            [
                "s_lshl_b32 s1, 32, 16",
                "s_or_b32 s1, 27, s1",
                "s_bfe_u32 s0, 0x08000000, s1",
            ],
            "s",
            1,
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Boundary.lean"
            path.write_text(
                verifier.IMPORTS
                + f"theorem case1 : ({ref} : BitVec 32) = 0 ∧ ({actual} : BitVec 32) = 1 := by decide +kernel\n#print axioms case1\n"
            )
            self.assertEqual(
                verifier.check(
                    ROOT, path, Path(tmp) / "log"
                ),
                {"case1": "PROVED"},
            )

    def test_exec_branch(self):
        save = "s_mov_b64 s[2:3], exec"
        tail = [
            "s_cbranch_execz .LBB0_2",
            "s_mov_b64 s[2:3], 0",
            ".LBB0_2:",
            "v_mov_b32_e32 v0, s3",
            "s_endpgm",
        ]
        with self.assertRaisesRegex(ValueError, "live"):
            verifier.exec_save(save, tail)
        verifier.exec_save(save, tail[1:])
        with self.assertRaisesRegex(ValueError, "live"):
            verifier.exec_save(save, ["s_mov_b32 s2, 0"] + tail[2:])

    def test_lds_output(self):
        read = "ds_read_b64_tr_b16 v[0:1], v1"
        addr = "v_or_b32_e32 v1, 0x10000, v0"
        target = '.amd_amdgpu_isa "amdgpu9.50-unknown-unknown-unknown-gfx950"\n'
        asm = target + f"f:\n  v_and_b32_e32 v0, 0x3f0, v0\n  {addr}\n  {read}\n.Lfunc_end0:\n"
        before = fixture(read).replace(
            "llc -mtriple=amdgcn", "llc -global-isel=0 -mtriple=amdgpu9.50"
        )
        after = before.replace("], v1", "], v2")

        def compare(right):
            (row,) = verifier.cases(before, after, lambda line: (asm, right))
            return row[3]

        self.assertIsNone(next(verifier.cases(before, after))[3])
        right = asm.replace("v1", "v2")
        for bad in (
            asm,
            right + right,
            right.replace("f:", "f: v_mov_b32_e32 v0, 0"),
            right.removeprefix(target),
            right.replace("gfx950", "gfx942"),
            right.replace("v_or", "v_xor"),
            right.replace("0x10000, v0", "0x10000, v5"),
        ):
            self.assertIsNone(compare(bad))
        self.check_proofs(
            [compare(right)[-1]], [compare(right.replace("0x10000", "0x10001"))[-1]]
        )

    def test_lds_filtered_addresses(self):
        target = "amdgpu9.50-unknown-unknown-unknown-gfx950"
        add = "v_add_u32_e32 v4, 0x10000, v0"
        read = "ds_read_b64_tr_b16 v[0:1], v4"
        second = "ds_read_b64_tr_b16 v[2:3], v4 offset:256"

        def source(selector, ops):
            return fixture("\n; CHECK-NEXT: ".join(ops)).replace(
                "llc -mtriple=amdgcn", f"llc -global-isel={selector} -mtriple=amdgpu9.50"
            )

        for selector in (0, 1):
            before = source(selector, [add, read, second])
            after = source(selector, [add, second, read])
            left, right = [checked_assembly(t, target) for t in (before, after)]

            def compare(text):
                row, = verifier.cases(before, after, lambda _: (left, text))
                return row

            self.assertIsNone(compare("")[3])
            self.assertIsNone(compare(right.replace("offset:256", "offset:4"))[3])
            row = compare(right)
            self.assertEqual(row[2], "lds")
            proof = row[3][-1]
            self.assertEqual(proof[1], proof[2])
            self.assertNotEqual(proof[1][0], proof[1][1])
            hidden = right.replace(add, "v_and_b32_e32 v0, 63, v0\n" + add)
            changed = compare(hidden)
            self.assertEqual(changed[2], "lds_output")
            self.assertIn("0x3f", str(changed[3][-1][2]))

    def test_lds_reduction(self):
        def source(addr):
            return f"""; RUN: llc -global-isel=1 -mtriple=amdgpu9.50 < %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(1) %out) {{
; CHECK-LABEL: f:
; CHECK-NEXT: v_add_u32_e32 {addr}, 0x10000, v0
; CHECK-NEXT: ds_read_b64_tr_b16 v[0:1], {addr}
; CHECK-NEXT: ds_read_b64_tr_b16 v[2:3], {addr} offset:256
; CHECK-NEXT: ds_read_b64_tr_b16 v[4:5], {addr} offset:512
  %a = call <4 x i16> @llvm.amdgcn.ds.read.tr16.b64.v4i16.p3(ptr addrspace(3) null)
  %b = call <4 x i16> @llvm.amdgcn.ds.read.tr16.b64.v4i16.p3(ptr addrspace(3) null)
  %c = call <4 x i16> @llvm.amdgcn.ds.read.tr16.b64.v4i16.p3(ptr addrspace(3) null)
  %x = xor <4 x i16> %a, %b
  %y = xor <4 x i16> %x, %c
  store <4 x i16> %y, ptr addrspace(1) %out
  ret void
}}
"""

        before, after = source("v6"), source("v7")
        target = "amdgpu9.50-unknown-unknown-unknown-gfx950"

        def assembly(text, ops):
            tail = f"""s_load_dwordx2 s[0:1], s[4:5], 0x24
s_waitcnt lgkmcnt(0)
{ops}
v_mov_b32_e32 v2, 0
global_store_dwordx2 v2, v[0:1], s[0:1]
s_endpgm
"""
            return checked_assembly(text, target).replace(".Lfunc", tail + ".Lfunc")

        left = assembly(before, """v_xor_b32_e32 v0, v0, v2
v_xor_b32_e32 v1, v1, v3
v_xor_b32_e32 v0, v0, v4
v_xor_b32_e32 v1, v1, v5""")
        right = assembly(after, """v_bitop3_b32 v0, v0, v4, v2 bitop3:0x96
v_bitop3_b32 v1, v1, v5, v3 bitop3:0x96""")

        def result(text):
            row, = verifier.cases(before, after, lambda _: (left, text))
            return row[3]

        for bad in (
            right.replace("s_waitcnt lgkmcnt(0)", ""),
            right.replace("s_waitcnt", "v_mov_b32_e32 v4, 0\ns_waitcnt"),
            right.replace("v5, v3", "v8, v3"),
            right.replace("dwordx2 v2,", "dwordx2 v3,"),
        ):
            self.assertIsNone(result(bad))
        self.check_proofs(
            [result(right)[-1]],
            [
                result(right.replace("v5, v3", "v4, v3"))[-1],
                result(right.replace("0x96", "0x97", 1))[-1],
            ],
        )

    def test_exec_output(self):
        run = "# RUN: llc -mtriple=amdgpu10.30 -mattr=+wavefrontsize64 -run-pass=si-optimize-exec-masking %s -o - | FileCheck --check-prefixes=GCN,GFX1030 %s"
        block = "name: f\nbody: |\n  bb.0:\n    liveins: $vgpr0, $vgpr1, $sgpr2\n"
        check = "V_CMPX_LT_F32_nosdst_e64 0, 1, 2"
        write = "    $vgpr1 = V_WRITELANE_B32 0, $sgpr2, $vgpr1\n"
        before = f"""{run}
---
# GCN-LABEL: name: f
# GFX1030: S_MOV_B64
# GFX1030-NEXT: {check}
{block}    $sgpr0_sgpr1 = V_CMP_LT_F32_e64 0, 1, 2, $vgpr0, 0, implicit $mode, implicit $exec
{write}    $sgpr2_sgpr3 = COPY $exec, implicit-def $exec
    $sgpr2_sgpr3 = S_AND_B64 $sgpr2_sgpr3, $sgpr0_sgpr1, implicit-def dead $scc
    $exec = S_MOV_B64_term $sgpr2_sgpr3
...
"""
        after = before.replace(
            "GFX1030: S_MOV_B64\n# GFX1030-NEXT:", "GFX1030-NOT: S_MOV_B64\n# GFX1030:"
        )
        mov = "    $sgpr2_sgpr3 = S_MOV_B64 $exec\n"
        target = (
            '  target triple = "amdgpu10.30"\n'
            "  define void @f() #0 {\n"
            "  }\n"
            '  attributes #0 = { "target-features"="+wavefrontsize64" }\n'
        )
        left = f"{target}---\n{block}{write}{mov}    {check}, $vgpr0, 0, implicit-def $exec, implicit $mode, implicit $exec\n...\n"
        right = left.replace(mov, "")
        with self.assertRaisesRegex(ValueError, "prefixes"):
            list(verifier.mir_cases(before, after))

        def compare(a, b):
            (row,) = verifier.mir_cases(before, after, lambda line: (a, b))
            return row[3]

        self.assertIsNotNone(compare(left, right))
        with self.assertRaisesRegex(ValueError, "target"):
            compare(left.replace("10.30", "11.00"), right)
        with self.assertRaisesRegex(ValueError, "target"):
            compare(left, right.replace("@f() #0", "@f() #1"))
        for old, new in (
            (left, left),
            (left, right.replace(write, "")),
            (
                left.replace("2, $vgpr0", "2, $vgpr1"),
                right.replace("2, $vgpr0", "2, $vgpr1"),
            ),
            (left, right.replace("...", "    S_ENDPGM 0, implicit $sgpr2\n...")),
        ):
            self.assertIsNone(compare(old, new))
        for bad in (
            write.replace("$vgpr1", "$vgpr0"),
            write.replace("$sgpr2", "$sgpr0"),
        ):
            with self.assertRaises(ValueError):
                verifier.exec_output(
                    before.replace(write, bad),
                    left.replace(write, bad),
                    right.replace(write, bad),
                    check,
                )

    def test_descriptor_copies(self):
        entry = [
            "bb.0:",
            "liveins: $vgpr0, $sgpr0",
            "%0:vgpr_32 = COPY $vgpr0",
            "%1:sgpr_32 = COPY $sgpr0",
        ]
        add = "%3:sreg_32 = S_ADD_I32 %2, %1, implicit-def dead $scc"
        desc = "%4:sgpr_128 = REG_SEQUENCE %2, %subreg.sub0, %1, %subreg.sub1, %1, %subreg.sub2, %1, %subreg.sub3"
        tail = [
            "%5:vgpr_32 = BUFFER_LOAD_DWORD_OFFSET %4, %3, 0, 0, 0, implicit $exec",
            "$vgpr0 = COPY %5",
            "SI_RETURN_TO_EPILOG $vgpr0",
        ]
        copy = "%2:sreg_32 = COPY %0"
        read = "%2:sreg_32_xm0 = V_READFIRSTLANE_B32 %0, implicit $exec"
        src = entry + [copy, add, desc] + tail
        direct = entry + [read, add, desc] + tail
        check = verifier.mir_descriptor
        # A scalar use of sub1 gives no uniformity evidence for sub0.
        other = add.replace("%2,", "%4.sub1,")
        mixed = entry + [copy, desc, other] + tail
        with self.assertRaisesRegex(ValueError, "broadcast"):
            check(mixed, entry + [read, desc, other] + tail)
        cmp = "V_CMPX_EQ_U32_nosdst_e32_term %2, %0, implicit-def $exec, implicit $exec"
        loop = [
            "bb.0:",
            "successors: %bb.1(0x80000000)",
            *entry[1:],
            "%6:sreg_32_xm0_xexec = S_MOV_B32 $exec_lo",
            "%7:sreg_32_xm0_xexec = S_MOV_B32 $exec_lo",
            "bb.1:",
            "successors: %bb.2(0x80000000)",
            "%8:sreg_32_xm0_xexec = PHI %7, %bb.0, %9, %bb.2",
            read,
            desc,
            other,
            cmp,
            "bb.2:",
            "successors: %bb.1(0x40000000), %bb.3(0x40000000)",
            tail[0],
            "%9:sreg_32_xm0_xexec = S_ANDN2_B32 %8, $exec_lo, implicit-def dead $scc",
            "$exec_lo = S_MOV_B32_term %9",
            "SI_WATERFALL_LOOP %bb.1, implicit $exec",
            "bb.3:",
            "$exec_lo = S_MOV_B32 %6",
            *tail[1:],
        ]
        with self.assertRaisesRegex(ValueError, "waterfall"):
            check(mixed, [op.replace("S_ANDN2", "S_AND") for op in loop])
        self.check_proofs(
            [check(src, direct), check(mixed, loop)],
            [
                check(src, [op.replace("%4, %3,", "%4, %1,") for op in direct]),
                check(
                    mixed,
                    [cmp.replace("%2, %0", "%1, %0") if x == cmp else x for x in loop],
                ),
            ],
        )

    def test_buffer_product(self):
        ops = [
            "v_readfirstlane_b32 s4, v0",
            "v_mad_u64_u32 v[0:1], s[0:1], v0, s6, 0",
            "s_ashr_i32 s0, s4, 31",
            "s_mul_i32 s4, s4, s7",
            "s_mul_i32 s1, s0, s6",
            "v_readfirstlane_b32 s5, v1",
            "s_add_i32 s4, s5, s4",
            "v_readfirstlane_b32 s0, v0",
            "s_add_i32 s1, s4, s1",
        ]
        product = verifier.buffer_product
        self.check_proofs(
            [product(ops)],
            [
                product(ops[:4] + ["s_mul_i32 s1, s0, s7"] + ops[5:]),
                product(ops[:-1] + ["s_add_i32 s1, s4, s0"]),
            ],
        )
        with self.assertRaises(ValueError):
            product(ops[:2] + ["s_ashr_i32 s0, s4, 30"] + ops[3:])

    def test_tensor_lane_reads(self):
        start = [
            "s_load_b128 s[8:11], s[4:5], 0x0 nv",
            "s_load_b96 s[12:14], s[4:5], 0x10 nv",
            "s_load_b128 s[16:19], s[4:5], 0x20 nv",
            "s_load_b512 s[32:47], s[4:5], 0x40 nv",
            "s_wait_kmcnt 0x0",
            "s_mov_b32 s0, 0x3ff",
            "v_dual_mov_b32 v1, 0 :: v_dual_bitop2_b32 v8, s0, v0 bitop3:0x40",
        ]
        copy = start + [
            "global_store_b32 v8, v8, s[12:13] scale_offset",
            "global_load_b32 v2, v1, s[8:9]",
            "s_wait_loadcnt 0x0",
            "v_readfirstlane_b32 s0, v2",
            "s_add_co_i32 s26, s0, s14",
            "s_getreg_b32 s24, hwreg(HW_REG_IB_STS2, 21, 4)",
            "s_mov_b32 s25, 0xffff0000",
            "s_cmp_eq_u32 s24, 15",
            "s_cselect_b32 s24, s25, 0xffff7fff",
            "s_and_b32 s25, s32, 0xffff",
            "s_and_b32 s24, s24, s32",
            "s_cmp_eq_u32 s25, 0xffff",
            "s_cselect_b32 s24, s24, s32",
            "s_mov_b32 s25, s33",
            "s_mov_b32 s27, s35",
            "s_mov_b32 s28, s36",
            "s_mov_b32 s29, s37",
            "s_mov_b32 s30, s38",
            "s_mov_b32 s31, s39",
            "tensor_load_to_lds s[16:19], s[24:31], s[40:43], s[44:47]",
            "global_load_b32 v2, v1, s[10:11]",
            "s_wait_loadcnt 0x0",
            "v_readfirstlane_b32 s0, v2",
            "s_add_co_i32 s18, s0, s14",
            "tensor_store_from_lds s[16:19], s[32:39]",
            "s_endpgm",
        ]
        mixed = start + [
            "global_store_b32 v8, v8, s[10:11] scale_offset",
            "global_load_b32 v2, v1, s[8:9]",
            "s_wait_loadcnt 0x0",
            "v_add_nc_u32_e32 v7, s12, v2",
            "v_mov_b64_e32 v[3:4], s[16:17]",
            "v_readfirstlane_b32 s0, v3",
            "v_readfirstlane_b32 s1, v4",
            "v_mov_b32_e32 v5, s19",
            "v_readfirstlane_b32 s3, v5",
            "v_bitop3_b32 v0, v7, v0, 0x3ff bitop3:0x78",
            "v_readfirstlane_b32 s2, v7",
            "tensor_store_from_lds s[0:3], s[32:39]",
            "global_store_b32 v8, v0, s[10:11] scale_offset",
            "s_endpgm",
        ]
        words = verifier.tensor_words
        with self.assertRaises(ValueError):
            words([op.replace("bitop3:0x78", "bitop3:0x7a") for op in mixed], True)
        with self.assertRaises(ValueError):
            words(mixed[:-2] + ["s_endpgm"], True)
        with self.assertRaises(ValueError):
            words([op.replace(" scale_offset", "") for op in mixed], True)
        self.check_proofs(
            [words(copy, False), words(mixed, True)],
            [
                words([op.replace("s14", "s13") for op in copy], False),
                words([op.replace("s0, v2", "s0, v0") for op in copy], False),
                words([op.replace("s18,", "s17,") for op in copy], False),
                words([op.replace("0xffff7fff", "0xffff3fff") for op in copy], False),
                words([op.replace("s24, 15", "s24, 14") for op in copy], False),
                words(
                    [op.replace("s24, s24, s32", "s24, s24, s33") for op in copy], False
                ),
                words([op.replace("s25, s33", "s25, s35") for op in copy], False),
                words([op.replace("s[40:43]", "s[44:47]") for op in copy], False),
                words([op.replace("s3, v5", "s3, v4") for op in mixed], True),
                words([op.replace("v0, v7,", "v0, v2,") for op in mixed], True),
                words([op.replace("v8, v0,", "v8, v7,") for op in mixed], True),
                words([op.replace("s[10:11]", "s[8:9]") for op in mixed], True),
                words([op.replace("s0, 0x3ff", "s0, 0xff") for op in copy], False),
            ],
        )
        for old, new in (
            ("bitop3:0x40", "bitop3:0x44"),
            ("s_wait_kmcnt 0x0", "s_wait_kmcnt 0x1"),
            ("s_wait_loadcnt 0x0", "s_wait_kmcnt 0x0"),
            ("s_wait_loadcnt 0x0", "v_mov_b32_e32 v2, s14\ns_wait_loadcnt 0x0"),
            ("s_wait_kmcnt 0x0", "s_mov_b32 s4, 0xff\ns_wait_kmcnt 0x0"),
            ("s[10:11]", "s[8:9]"),
            ("s[32:39]", "s[32:35]"),
            ("IB_STS2, 21", "IB_STS2, 20"),
            ("s24, 15", "s24, 15\ns_and_b32 s25, s25, s32"),
            ("s0, s14", "s0, s14\ns_mov_b32 exec_lo, 0"),
        ):
            with self.assertRaises(ValueError):
                words("\n".join(copy).replace(old, new).splitlines(), False)

    def test_emitted_encodings(self):
        cmd = "; RUN: llc -mtriple=amdgpu13.10 -show-mc-encoding < %s"
        op = "s_wait_samplecnt 0x0"
        encoding = "; encoding: [0x00,0x00,0xc2,0xbf]"
        block = f"; GCN-NEXT: {op} {encoding}"
        asm = (
            f"f:\n  {op}     {encoding}\n.Lfunc_end0:\n"
            '.amd_amdgpu_isa "amdgpu13.10-unknown-unknown-unknown-gfx1310"\n'
        )

        def match(pair):
            verifier.match_assembly(pair, cmd, "f", block, {"GCN"}, block, {"GCN"})

        self.assertEqual(verifier.checks(block, {"GCN"}), [op])
        match([asm, asm])
        for bad in (asm.replace("0xc2", "0xc3"), asm.replace(encoding, "")):
            for pair in ([asm, bad], [bad, asm]):
                with self.assertRaisesRegex(ValueError, "assembly disagrees"):
                    match(pair)

    def test_indexed_image_width(self):
        def check(op, mask, end, flags=""):
            wait = "load" if op == "load" else "sample"
            sampler = ", s[0:3]" if op.startswith(("gather4", "sample")) else ""
            dim = "2D_MSAA" if op == "msaa_load" else "2D"
            verifier.image_trace([
                f"image_{op} v[0:{end}], [v4, v5], rsrcidx(v6){sampler} "
                f"dmask:0x{mask:x} dim:SQ_RSRC_IMG_{dim}{flags}",
                f"s_wait_{wait}cnt 0x0",
            ])

        for op, mask, end, flags in (
            ("sample", 0xa, 1, ""),
            ("load", 0x7, 3, " tfe"),
            ("gather4", 0x4, 3, ""),
            ("msaa_load", 0x1, 2, " unorm tfe d16"),
        ):
            check(op, mask, end, flags)
            with self.assertRaises(ValueError):
                check(op, mask, 2 if end != 2 else 3, flags)
        for op in ("gather4", "msaa_load"):
            with self.assertRaises(ValueError):
                check(op, 3, 3)
        with self.assertRaises(ValueError):
            check("load_unknown", 3, 1)

    def test_image_rename(self):
        wqm = ["s_mov_b32 s4, exec_lo", "s_wqm_b32 exec_lo, exec_lo"]
        restore = "s_and_b32 exec_lo, exec_lo, s4"
        sample = (
            "image_sample v[0:3], v5, rsrcidx(v4), s[0:3] dmask:0xf dim:SQ_RSRC_IMG_1D"
        )
        wait = "s_wait_samplecnt 0x0"
        before = wqm + [
            "v_dual_mov_b32 v5, v1 :: v_dual_mov_b32 v4, v0",
            restore,
            sample,
            wait,
        ]
        after = wqm + [
            restore,
            sample.replace("0:3", "1:4", 1).replace("v5", "v1").replace("v4", "v0"),
            wait,
            "v_dual_mov_b32 v1, v2 :: v_dual_mov_b32 v0, v1",
            "v_dual_mov_b32 v3, v4 :: v_dual_mov_b32 v2, v3",
        ]

        # Both right-hand moves must see the old value of the left destination.
        def rename(old, new):
            return verifier.image_rename(old, new)[-1]

        tfe = [
            "v_mov_b32_e32 v2, 0",
            "v_mov_b32_e32 v3, 0",
            "image_load v[2:3], v1, rsrcidx(v0) dmask:0x1 dim:SQ_RSRC_IMG_1D tfe",
            "s_wait_loadcnt 0x0",
            "v_mov_b32_e32 v0, v2",
            "global_store_b32 v6, v3, s[0:1]",
        ]
        self.check_proofs(
            [rename(before, after)],
            [
                rename(
                    before, [x.replace("rsrcidx(v0)", "rsrcidx(v1)") for x in after]
                ),
                rename(before, after[:-1]),
                rename(tfe, tfe[1:]),
                rename(tfe, tfe[:-1] + [tfe[-1].replace("v3", "v2")]),
            ],
        )
        for old, new in (
            (restore, "s_and_b32 exec_lo, exec_lo, s5"),
            ("dmask:0xf", "dmask:0x3"),
            (wait, "s_wait_samplecnt 0x1"),
            ("v0, v1", "v1, v1"),
            ("v3, v4", "v3, v256"),
        ):
            with self.assertRaises(ValueError):
                rename(before, [x.replace(old, new) for x in after])

        # Agreement alone cannot rule out a shared routing error.
        wrong_status = tfe[:-1] + [tfe[-1].replace("v3", "v2")]
        stale_status = tfe[:1] + tfe[2:]
        wrong_return = after[:-1] + [after[-1].replace("v3, v4", "v3, v2")]
        forwarded = tfe[:-1] + ["v_mov_b32_e32 v5, v3", tfe[-1].replace("v3", "v5")]
        self.check_proofs(
            [rename(tfe, forwarded)],
            [rename(ops, ops) for ops in (wrong_status, stale_status, wrong_return)],
        )

    def test_av_load(self):
        def program(start, late):
            wait = "s_wait_xcnt 0x0"
            return [
                "global_load_b128 v[0:3], v0, s[0:1] offset:128",
                "s_wait_loadcnt 0x0",
                *([] if late else [wait]),
                *(f"v_readfirstlane_b32 s{start + i}, v{i}" for i in range(4)),
                *([wait] if late else []),
                *(
                    f"v_dual_mov_b32 v{i}, s{start + i} :: v_dual_mov_b32 v{i + 1}, s{start + i + 1}"
                    for i in (0, 2)
                ),
                "s_set_pc_i64 s[30:31]",
            ]

        before = program(0, False)
        after = program(2, True)

        def compare(ops):
            return verifier.av_load(before, ops, True)[-1]

        self.check_proofs(
            [compare(after)],
            [
                compare([op.replace(old, new) for op in after])
                for old, new in (
                    ("v0, s2", "v0, s3"),
                    ("s5, v3", "s5, v2"),
                    ("s3, v1", "s2, v1"),
                )
            ],
        )
        changed = [after[0].replace("s[0:1]", "s[4:5]"), *after[1:]]
        self.check_proofs([], [compare(program(0, True)), compare(changed)])
        for bad in (
            after[:5] + after[6:],
            after[:1] + after[2:],
            [after[0].replace("128", "64", 1), *after[1:]],
            [after[0].replace("offset:128", "offset:64"), *after[1:]],
        ):
            with self.assertRaises(ValueError):
                compare(bad)

    def test_buffer_loop(self):
        def kernel(mask, setup):
            ops = [
                "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
                "s_mov_b64 s[64:65], 0",
                "v_nop",
                "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
                "s_clause 0x1",
                "s_load_b32 s6, s[4:5], 0x34 nv",
                "s_load_b128 s[0:3], s[4:5], 0x24 nv",
                *setup,
                ".LBB0_1:",
                "; =>This Inner Loop Header: Depth=1",
                "buffer_load_b32 v2, v1, s[0:3], null idxen th:TH_LOAD_NT",
                "s_wait_loadcnt 0x0",
                "v_cmp_ne_u32_e32 vcc_lo, v2, v0",
                f"s_or_b32 {mask}, vcc_lo, {mask}",
                f"s_and_not1_b32 exec_lo, exec_lo, {mask}",
                "s_cbranch_execnz .LBB0_1",
                "s_endpgm",
            ]
            return (
                "; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s\n"
                "define amdgpu_kernel void @f() {\n"
                "; CHECK-LABEL: f:\n; CHECK: ; %bb.0:\n"
                + "".join(f"; CHECK-NEXT: {op}\n" for op in ops)
                + "  %x = call i32 @llvm.amdgcn.struct.atomic.buffer.load.i32()\n  ret void\n}"
            )

        wait = "s_wait_xcnt 0x0"
        ready = "s_wait_kmcnt 0x0"
        before = kernel(
            "s4",
            [
                "v_and_b32_e32 v0, 0x3ff, v0",
                wait,
                "s_mov_b32 s4, 0",
                ready,
                "v_mov_b32_e32 v1, s6",
            ],
        )
        dual = "v_dual_mov_b32 v1, s6 :: v_dual_bitop2_b32 v0, s4, v0 bitop3:0x40"
        after = kernel(
            "s6", [wait, "s_mov_b32 s4, 0x3ff", ready, dual, "s_mov_b32 s6, 0"]
        )

        def compare(new):
            (row,) = verifier.cases(before, new)
            self.assertEqual(row[2], "buffer_loop")
            return row[3]

        self.check_proofs(
            [compare(after)[-1]],
            [
                compare(after.replace(old, new))[-1]
                for old, new in (
                    ("v1, s6", "v1, s0"),
                    ("0x3ff", "4"),
                    ("s6, 0\n", "s6, 4\n"),
                )
            ],
        )
        for old, new in (
            (wait, "v_nop"),
            ("0x24", "0x28"),
            ("vcc_lo, v2", "vcc_lo, v1"),
            ("exec_lo, s6", "exec_lo, s4"),
            ("execnz .LBB0", "execnz .LBB1"),
            ("CHECK-NEXT", "CHECK"),
        ):
            self.assertIsNone(compare(after.replace(old, new)))

        # KMCNT retires the kernarg address even without an XCNT wait.
        early = kernel("s6", [ready, "s_mov_b32 s4, 0x3ff", dual, "s_mov_b32 s6, 0"])
        unsafe = after.replace("; CHECK-NEXT: s_wait_xcnt 0x0\n", "")
        self.check_proofs([compare(early)[-1]], [compare(unsafe)[-1]])
        self.assertIsNone(compare(early.replace(ready, wait)))

        # XCNT releases the address, but the index and descriptor can still
        # write their destination words until KMCNT reaches zero.
        for reg in ("s6", "s1"):
            clobber = f"s_mov_b32 {reg}, 0"
            changed = after.replace(ready, f"{clobber}\n; CHECK-NEXT: {ready}")
            self.assertIsNone(compare(changed))
        self.assertIsNone(compare(after.replace("s_load_b32 s6", "s_load_b32 s0")))
        pending = dual.replace("s6", "0").replace("s4", "s1")
        changed = kernel("s6", [wait, pending, ready, "s_mov_b32 s6, 0"])
        self.assertIsNone(compare(changed))

        # Both offsets start at four. Packing into s5 destroys only the
        # next iteration's address, after the current load has completed.
        def packed(text, offset):
            return (
                text.replace(".LBB0_1:", f"s_mov_b32 {offset}, 4\n; CHECK-NEXT: .LBB0_1:")
                .replace("s_wait_loadcnt", f"{wait}\n; CHECK-NEXT: s_wait_loadcnt")
                .replace("b32 v2, v1, s[0:3], null", f"b64 v[2:3], v1, s[0:3], {offset}")
                .replace(
                    "v_cmp_ne_u32_e32 vcc_lo, v2",
                    "v_readfirstlane_b32 s4, v2\n; CHECK-NEXT: v_readfirstlane_b32 s5, v3\n"
                    "; CHECK-NEXT: s_pack_ll_b32_b16 s4, s4, s5\n"
                    "; CHECK-NEXT: v_cmp_ne_u32_e32 vcc_lo, s4",
                )
            )

        good = packed(after, "s7")
        (valid,) = verifier.cases(packed(early, "s7"), good)
        self.assertIsNotNone(valid[3])
        bad = packed(after, "s5")
        for left, right in ((good, bad), (bad, good)):
            (row,) = verifier.cases(left, right)
            self.assertEqual(row[2], "buffer_loop")
            self.assertIsNone(row[3])
            self.assertEqual(row[4], "clobbered buffer loop address")

        for changed in (
            after.replace("b32 v2, v1", "b32 v1, v1").replace("vcc_lo, v2", "vcc_lo, v1"),
            after.replace(".LBB0_1:", ".LBB0_1:\n; CHECK-NEXT: s_mov_b32 s6, 0"),
        ):
            self.assertIsNone(compare(changed))

        def flat(text, waits):
            return text.replace("b32 v2, v1", "b64 v[2:3], v1").replace(
                "v_cmp_ne_u32_e32",
                "flat_load_b32 v2, v[2:3]\n; CHECK-NEXT: "
                + "\n; CHECK-NEXT: ".join([*waits, "v_cmp_ne_u32_e32"]),
            )

        vm, ds = "s_wait_loadcnt 0x0", "s_wait_dscnt 0x0"
        combined = flat(before, ["s_wait_loadcnt_dscnt 0x0"])

        def proof(left, right):
            (row,) = verifier.cases(left, right)
            self.assertEqual(row[2], "buffer_loop")
            return row[3][-1]

        split = flat(after, [ds, vm])
        self.check_proofs(
            [proof(combined, split)],
            [proof(combined, flat(after, [vm])), proof(flat(before, [ds]), split)],
        )

    def test_sad_rename(self):
        def kernel(reg, mask, cmp):
            return [
                f"s_sub_co_i32 {reg}, s0, s1",
                f"s_cmp_le_u32 {cmp}, s2",
                f"s_cselect_b32 s3, {reg}, s1",
                f"v_sub_co_u32 v0, {reg}, s1, {reg}",
                f"v_cndmask_b32_e64 v0, v0, s3, {mask}",
                "global_store_b32 v1, v0, s[6:7]",
                "s_endpgm",
            ]

        before = kernel("s4", "s4", "s4")

        def compare(mask="s5", cmp="s5"):
            return verifier.scalar_rename(before, kernel("s5", mask, cmp))[-1]

        self.check_proofs([compare()], [compare(mask="s4"), compare(cmp="s4")])
        changed = kernel("s5", "s5", "s5")
        changed[1] = "s_cmp_gt_u32 s5, s2"
        with self.assertRaisesRegex(ValueError, "scalar rename"):
            verifier.scalar_rename(before, changed)

    def test_atomic_flow(self):
        def kernel(mask, restore, lane, arg):
            return f"""; RUN: llc -mtriple=amdgpu13.10 -amdgpu-atomic-optimizer-strategy=DPP < %s | FileCheck %s
define amdgpu_kernel void @f() {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b128 s[0:3], s[4:5], 0x24 nv
; CHECK-NEXT: v_readlane_b32 s6, v1, {lane}
; CHECK-NEXT: s_mov_b32 s{mask}, exec_lo
; CHECK-NEXT: v_cmpx_eq_u32_e32 0, v0
; CHECK-NEXT: s_cbranch_execz .LBB0_2
; CHECK-NEXT: ; %bb.1:
; CHECK-NEXT: v_mov_b32_e32 v0, s{arg}
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: buffer_atomic_add_u32 v0, off, s[0:3], null th:TH_ATOMIC_RETURN
; CHECK-NEXT: .LBB0_2:
; CHECK-NEXT: s_or_b32 exec_lo, exec_lo, s{restore}
; CHECK-NEXT: s_endpgm
  ret void
}}"""

        def compare(mask=8, restore=8, lane=31, arg=6):
            (row,) = verifier.cases(
                kernel(7, 7, 31, 6), kernel(mask, restore, lane, arg)
            )
            self.assertEqual(row[2], "atomic_flow")
            return row[3][-1]

        before, after = kernel(7, 7, 31, 6), kernel(8, 8, 31, 6)
        target = "amdgpu13.10-unknown-unknown-unknown-gfx1310"
        left, right = checked_assembly(before, target), checked_assembly(after, target)
        for asm in (right, right.replace(".LBB0_2:", ".LBB0_3:"), right.replace("v1, 31", "v1, 15")):
            (row,) = verifier.cases(before, after, lambda line: (left, asm))
            self.assertEqual(row[3] is not None, asm == right)

        self.check_proofs(
            [compare()],
            [compare(restore=7), compare(lane=15), compare(arg=8)],
        )
        with self.assertRaisesRegex(ValueError, "pending scalar load"):
            verifier.kernel_dataflow(
                ["s_load_b64 s[0:1], s[4:5], 0x24 nv", "s_mov_b32 s2, s1", "s_endpgm"],
                [],
            )

    def test_fp64_atomic_flow(self):
        def kernel(offset, use, store, wait):
            return f"""; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_kernel void @f() {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b96 s[8:10], s[4:5], 0x34 nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: v_mov_b64_e32 v[0:1], s[8:9]
; CHECK-NEXT: s_mov_b32 s{offset}, 4
; CHECK-NEXT: buffer_atomic_add_f64 v[0:1], v2, s[0:3], s{use} offen th:TH_ATOMIC_NT_RETURN
; CHECK-NEXT: s_wait_{wait}cnt 0x0
; CHECK-NEXT: s_load_b64 s[0:1], s[4:5], 0x44 nv
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: global_store_b64 v3, v[0:1], {store}
; CHECK-NEXT: s_endpgm
  ret void
}}"""

        def compare(use=8, store="s[0:1]", wait="x"):
            (row,) = verifier.cases(
                kernel(6, 6, "s[0:1]", "x"), kernel(8, use, store, wait)
            )
            self.assertEqual(row[2], "atomic_flow")
            return row[3]

        self.check_proofs(
            [compare()[-1]],
            [compare(wait="km")[-1], compare(use=6)[-1], compare(store="s[2:3]")[-1]],
        )

    def check_load_waits(self, good, bad):
        def proof(ops):
            path = [*ops, "s_endpgm"]
            return verifier.kernel_dataflow(path, path)[-1]

        # Different instructions can project to the same access trace.
        self.check_proofs(
            list(dict.fromkeys(map(proof, good))),
            list(dict.fromkeys(map(proof, bad))),
        )

    def test_atomic_return_readiness(self):
        wide = "buffer_atomic_add_f64 v[0:1], v2, s[0:3], s6 offen th:TH_ATOMIC_NT_RETURN"
        narrow = "buffer_atomic_min_num_f32 v0, v1, s[0:3], s8 offen th:TH_ATOMIC_NT_RETURN"
        swap = "buffer_atomic_cmpswap_b32 v[2:3], off, s[8:11], null th:TH_ATOMIC_RETURN"
        add = "global_atomic_add_u32 v2, v1, v3, s[2:3] th:TH_ATOMIC_RETURN cfs:CFS_64B"
        sub = "buffer_atomic_sub_u64 v[6:7], off, s[8:11], null th:TH_ATOMIC_RETURN"
        good = [[swap, "v_mov_b32_e32 v3, 0"]]
        bad = []
        with self.assertRaisesRegex(ValueError, "invalid vector load"):
            verifier.load_events([sub.replace("v[6:7]", "v6")], partial=True)
        for atomic, use in (
            (swap, "v_cmp_eq_u32_e32 vcc, v2, v1"),
            (add, "v_mov_b32_e32 v2, 0"),
            (sub, "v_readlane_b32 s0, v7, 31"),
            (wide, "global_store_b64 v3, v[0:1], s[4:5]"),
            (wide, "v_mov_b32_e32 v1, 0"),
            (narrow, "ds_store_b32 v2, v0"),
        ):
            for wait in ("s_wait_xcnt 0x0", "s_wait_kmcnt 0x0", "s_wait_loadcnt 0x1"):
                bad.append([atomic, wait, use])
            for wait in ("s_wait_loadcnt 0x0", "s_wait_loadcnt_dscnt 0x0"):
                good.append([atomic, wait, use])
        self.check_load_waits(good, bad)

    def test_atomic_copy_liveness(self):
        before = """; RUN: llc -mtriple=amdgpu13.10 -amdgpu-atomic-optimizer-strategy=DPP < %s | FileCheck %s
define amdgpu_kernel void @f() {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: ds_swizzle_b32 v1, v0 offset:1
; CHECK-NEXT: s_mov_b32 s0, s1
; CHECK-NEXT: s_mov_b32 s1, exec_lo
; CHECK-NEXT: v_cmpx_eq_u32_e32 0, v0
; CHECK-NEXT: s_cbranch_execz .LBB0_2
; CHECK-NEXT: v_mov_b32_e32 v0, s0
; CHECK-NEXT: ds_add_u32 v4, v0
; CHECK-NEXT: .LBB0_2:
; CHECK-NEXT: s_endpgm
  ret void
}"""
        after = "\n".join(x for x in before.splitlines() if "s_mov_" not in x)
        (row,) = verifier.cases(before, after.replace("v0, s0", "v0, s1"))
        self.assertEqual(row[2], "liveness")
        self.assertIsNotNone(row[3])
        (stale,) = verifier.cases(before, after)
        self.assertIsNone(stale[3])

    def test_atomic_mad_low_word(self):
        def trace(hi, store):
            return [
                f"s_mov_b32 s5, {hi}",
                "v_mad_co_u64_u32 v[0:1], null, s0, v0, s[4:5]",
                "v_mov_b32_e32 v1, 0" if store == "v0" else "v_mov_b32_e32 v0, 0",
                f"global_store_b32 v1, {store}, s[2:3]",
                "s_endpgm",
            ]

        def compare(store):
            return verifier.kernel_dataflow(trace(0, store), trace(-1, store))[-1]

        self.check_proofs([compare("v0")], [compare("v1")])

    def test_monitor_scope(self):
        old = """; RUN: llc -global-isel=1 -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_ps void @f(ptr addrspace(1) %p, ptr addrspace(1) %out) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %entry
; CHECK-NEXT: global_load_monitor_b128 v[4:7], v[0:1], off offset:32
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: global_store_b128 v[2:3], v[4:7], off
; CHECK-NEXT: s_endpgm
entry:
  %gep = getelementptr i64, ptr addrspace(1) %p, i32 4
  %v = call <4 x i32> @llvm.amdgcn.global.load.monitor.b128.v4i32(ptr addrspace(1) %gep, i32 5, metadata !7)
  store <4 x i32> %v, ptr addrspace(1) %out
  ret void
}
!7 = !{ !"workgroup" }
"""
        new = old.replace("offset:32", "offset:32 scope:SCOPE_SE")

        def proof(a, b):
            pair = checked_assembly(a), checked_assembly(b)
            (row,) = verifier.cases(a, b, lambda line: pair)
            self.assertEqual(row[2], "monitor_scope")
            self.assertIsNotNone(row[3], row[4])
            return row[3][-1]

        self.check_proofs(
            [proof(old, new)],
            [
                proof(old, new.replace("SCOPE_SE", "SCOPE_CU")),
                proof(old.replace("0x0", "0x1"), new.replace("0x0", "0x1")),
            ],
        )
        for a, b in [
            (old, new.replace("workgroup", "agent")),
            (old, new.replace("offset:32", "offset:16")),
            (old, new.replace("metadata !7", "metadata !8")),
            (old.replace("[4:7], off", "[0:3], off"), new.replace("[4:7], off", "[0:3], off")),
            (old, new.replace("s_wait_loadcnt", "s_wait_storecnt")),
        ]:
            (row,) = verifier.cases(a, b)
            self.assertIsNone(row[3])
        for asm in (old, new):
            (row,) = verifier.cases(old, new, lambda line: [checked_assembly(asm)] * 2)
            self.assertIsNone(row[3])

    def test_zero_wait(self):
        run = "; RUN: llc -global-isel=1 -mtriple=amdgpu12.00 < %s | FileCheck %s\n"
        added = run.replace("< %s", "-mattr=-bvh-ray-tracing-insts < %s")
        body = """define amdgpu_ps void @f() {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_wait_loadcnt_dscnt 0x0
; CHECK-NEXT: s_endpgm
  call void @llvm.amdgcn.s.wait.loadcnt(i16 0)
  call void @llvm.amdgcn.s.wait.dscnt(i16 0)
  ret void
}"""
        target = verifier.ASSEMBLY_TARGETS["amdgpu12.00"]

        def extract(text, asm):
            def output(line, *, head_only):
                self.assertTrue(head_only)
                self.assertEqual(line, 2)
                return [asm]

            (row,) = verifier.cases(run + text, run + added + text, output)
            return row[3]

        single = body.replace("loadcnt_dscnt", "bvhcnt").replace("loadcnt", "bvhcnt")
        single = single.replace("  call void @llvm.amdgcn.s.wait.dscnt(i16 0)\n", "")
        proofs = []
        for text in (body, body.replace("loadcnt", "storecnt"), single):
            asm = checked_assembly(text, target)
            proofs.append(extract(text, asm)[-1])
            for bad in (asm.replace("0x0", "0x1"), asm.replace("gfx1200", "gfx1310")):
                self.assertIsNone(extract(text, bad))
        self.assertEqual(proofs, [
            ("zero_wait", ("vmcnt", "dscnt")),
            ("zero_wait", ("vscnt", "dscnt")),
            ("zero_wait", ("bvhcnt",)),
        ])
        self.check_proofs(proofs, [])
        for bad in (
            body.replace("i16 0", "i16 1"),
            body.replace("loadcnt_dscnt", "loadcnt"),
            body.replace("loadcnt_dscnt", "storecnt_dscnt"),
            body.replace("CHECK-NEXT: s_wait", "CHECK: s_wait"),
            body.replace("ret void", "call void @other()\n  ret void"),
        ):
            self.assertIsNone(extract(bad, checked_assembly(bad, target)))

    def test_mir_bvh_wait(self):
        run = (
            "# RUN: llc -mtriple=amdgpu13.10 -run-pass=si-insert-waitcnts,post-RA-hazard-rec "
            "%s -o - | FileCheck -check-prefix=GFX1310 %s\n"
        )
        header = "---\nname: f\nbody: |\n  bb.0:\n"
        perm = "$vgpr0_vgpr1 = V_PERM_PK16_B4_U4_e64 $vgpr0, $vgpr1, $vgpr2_vgpr3, implicit $exec"
        mov = "$vgpr4 = V_MOV_B32_e32 0, implicit $exec"
        ops = ["S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0", "S_WAIT_EXPCNT 0", "S_WAIT_SAMPLECNT 0",
               "S_WAIT_BVHCNT 0", "S_WAIT_KMCNT 0", perm, mov]
        checks = "    ; GFX1310-LABEL: name: f\n    ; GFX1310: " + ops[0] + "\n"
        checks += "".join(f"    ; GFX1310-NEXT: {op}\n" for op in ops[1:])
        old = run + header + checks + f"    {perm}\n    {mov}\n...\n"
        new = old.replace("    ; GFX1310-NEXT: S_WAIT_BVHCNT 0\n", "")
        asm = '--- |\n  target triple = "amdgpu13.10"\n...\n' + header
        base = asm + "".join(f"    {op}\n" for op in ops) + "...\n"
        head = base.replace("    S_WAIT_BVHCNT 0\n", "")
        (row,) = verifier.mir_cases(old, new, lambda line: [base, head])
        self.assertEqual(row[3][-1], ("bvh_wait",))
        for bad in (base, head.replace("$exec", "$vcc"), head.replace("S_WAIT_KMCNT 0", "S_WAIT_KMCNT 1")):
            self.assertIsNone(next(verifier.mir_cases(old, new, lambda line: [base, bad]))[3])
        self.assertIsNone(next(verifier.mir_cases(old, new, lambda line: [head, head]))[3])
        with self.assertRaises(ValueError):
            list(verifier.mir_cases(old, new.replace("S_WAIT_EXPCNT 0", "S_WAIT_EXPCNT 1")))

    def test_bvh_wait(self):
        old = """; RUN: llc -mtriple=amdgpu13.10 < %s | FileCheck %s
define i32 @f(i32 %x) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_wait_samplecnt 0x0
; CHECK-NEXT: s_wait_bvhcnt 0x0
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: s_delay_alu instid0(VALU_DEP_1)
; CHECK-NEXT: s_set_pc_i64 s[30:31]
  ret i32 %x
}"""
        new = old.replace("; CHECK-NEXT: s_wait_bvhcnt 0x0\n", "")
        target = verifier.ASSEMBLY_TARGETS["amdgpu13.10"]
        pair = [checked_assembly(text, target) for text in (old, new)]
        (row,) = verifier.cases(old, new, lambda line: pair)
        self.assertEqual(row[2], "bvh_wait")
        self.check_proofs([row[3][-1]], [])
        for bad in (
            new.replace("; CHECK-NEXT: s_wait_samplecnt 0x0\n", ""),
            new.replace("kmcnt", "bvhcnt"),
            new.replace("VALU_DEP_1", "VALU_DEP_2"),
            new.replace("ret i32 %x", "ret i32 0"),
            new.replace("CHECK-NEXT: s_wait", "CHECK: s_wait"),
        ):
            self.assertIsNone(next(verifier.cases(old, bad))[3])
        for triple in ("amdgpu12.00", "amdgpu13.10 -mattr=+bvh-ray-tracing-insts"):
            inputs = [x.replace("amdgpu13.10", triple) for x in (old, new)]
            self.assertIsNone(next(verifier.cases(*inputs))[3])
        for asm in (pair[:1] * 2, pair[1:] * 2, [pair[0], pair[1].replace("gfx1310", "gfx1200")]):
            self.assertIsNone(next(verifier.cases(old, new, lambda line: asm))[3])

    def test_bvh_size(self):
        old = """; RUN: llc -mtriple=amdgpu13.10 -show-mc-encoding -mattr=+real-true16 < %s | FileCheck -check-prefix=GFX13 %s
define void @f() {
; GFX13-LABEL: f:
; GFX13: ; %bb.0:
; GFX13-NEXT: s_wait_bvhcnt 0x0 ; encoding: [0x00,0x00,0xc3,0xbf]
; GFX13-NEXT: s_set_pc_i64 s[30:31] ; encoding: [0x1e,0x20,0x80,0xbe]
  ret void
}

; GFX1250: codeLenInByte = 4
; GFX13: codeLenInByte = 8
"""
        new = "".join(line for line in old.splitlines(True) if "s_wait_bvhcnt" not in line)
        new = new.replace("codeLenInByte = 8", "codeLenInByte = 4")
        target = verifier.ASSEMBLY_TARGETS["amdgpu13.10"]

        def asm(text, length):
            return checked_assembly(text.replace("GFX13", "CHECK"), target) + (
                f"\n.size f, .Lfunc_end0-f\n; codeLenInByte = {length}\n"
            )

        base, head = asm(old, 8), asm(new, 4)
        self.assertTrue(next(verifier.cases(old, new, lambda line: [base, head]))[3])
        for bad in (head.replace("Byte = 4", "Byte = 8"), head.replace("0x80", "0x81")):
            self.assertIsNone(next(verifier.cases(old, new, lambda line: [base, bad]))[3])
        for bad in (old.replace("0xc3", "0xc2"), old.replace("Byte = 8", "Byte = 7")):
            self.assertIsNone(next(verifier.cases(bad, new))[3])
        self.assertIsNone(next(verifier.cases(old, new.replace("0x80", "0x81")))[3])

    def test_bvh_with_opt(self):
        old = """; RUN: llc -mtriple=amdgpu13.10-amd-amdhsa < %s | FileCheck --check-prefixes=LLC %s
; RUN: opt -S -mtriple=amdgpu-amd-amdhsa -passes=amdgpu-promote-alloca < %s | FileCheck --check-prefixes=OPT %s
define void @f() {
; LLC-LABEL: f:
; LLC: ; %bb.0:
; LLC-NEXT: s_wait_bvhcnt 0x0
; LLC-NEXT: s_set_pc_i64 s[30:31]
; OPT-LABEL: define void @f(
; OPT: ret void
  ret void
}"""
        new = old.replace("; LLC-NEXT: s_wait_bvhcnt 0x0\n", "")
        (row,) = verifier.cases(old, new)
        self.assertEqual(row[1:3], (1, "bvh_wait"))
        self.assertTrue(row[3])
        with self.assertRaises(ValueError):
            list(verifier.cases(old, new.replace("OPT: ret void", "OPT: unreachable")))

    def test_cfs_rmw(self):
        text = """; RUN: llc -mtriple=amdgpu13.10 < %s | FileCheck %s
define float @f(ptr addrspace(7) inreg %ptr, float %val) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: buffer_load_b32 v0, v3, s[0:3], null offen
; CHECK-NEXT: global_wb scope:SCOPE_DEV
; CHECK-NEXT: buffer_atomic_cmpswap_b32 v[0:1], v3, s[0:3], null offen th:TH_ATOMIC_RETURN cfs:CFS_64B
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: global_inv scope:SCOPE_DEV
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: s_set_pc_i64 s[30:31]
  %gep = getelementptr float, ptr addrspace(7) %ptr, i32 256
  %result = atomicrmw fadd ptr addrspace(7) %gep, float %val syncscope("agent") seq_cst, !amdgpu.cfs !{i32 2}
  ret float %result
}"""
        asm = checked_assembly(text, "amdgpu13.10-unknown-unknown-unknown-gfx1310")
        (row,) = verifier.cases("", text, lambda line: [asm])
        self.assertEqual(row[2], "cfs_rmw")
        self.assertEqual(row[3][-1], ("cfs_policy", 2, 0, 1, 257))
        for bad in (
            text.replace(" cfs:CFS_64B", "").replace("null offen", "null offen cfs:CFS_64B", 1),
            text.replace("atomicrmw fadd", "atomicrmw fsub"),
            text.replace("global_inv scope:SCOPE_DEV", "global_inv scope:SCOPE_SYS"),
            text.replace("s_wait_loadcnt 0x0", "s_wait_loadcnt 0x1", 1),
            text.replace("ret float %result", "ret float %val"),
        ):
            self.assertIsNone(next(verifier.cases("", bad))[3])

        ir = [
            "define amdgpu_kernel void @f(ptr %in, float %val, ptr %out) {", "entry:",
            "%old = atomicrmw fadd ptr %in, float %val monotonic, !amdgpu.cfs !{i32 1}",
            "store float %old, ptr %out", "ret void", "}",
        ]
        ops = [
            "flat_load_b32 v0, v1, s[0:1]",
            "flat_atomic_cmpswap_b32 v0, v1, v[2:3], s[0:1] th:TH_ATOMIC_RETURN scope:SCOPE_SYS cfs:CFS_128B",
            "s_wait_loadcnt_dscnt 0x0", "flat_store_b32 v1, v0, s[0:1]", "s_endpgm",
        ]
        self.check_proofs(
            [verifier.cfs_rmw(ir, ops), row[3][-1]],
            [
                verifier.cfs_rmw(ir, [op.replace("SCOPE_SYS", "SCOPE_DEV") for op in ops]),
                verifier.cfs_rmw(ir, [op.replace("128B", "64B") for op in ops]),
                verifier.cfs_rmw(ir, [op.replace(" th:TH_ATOMIC_RETURN", "") for op in ops]),
            ],
        )
        with self.assertRaisesRegex(ValueError, "flat wait"):
            verifier.cfs_rmw(ir, ops[:2] + ops[3:])

        ir = [
            "define amdgpu_kernel void @f(ptr addrspace(1) %out, ptr addrspace(1) %in, i32 %val) {",
            "entry:", "%old = atomicrmw add ptr addrspace(1) %in, i32 %val monotonic, !amdgpu.cfs !{i32 3}",
            "store i32 %old, ptr addrspace(1) %out", "ret void", "}",
        ]
        ops = [
            "global_atomic_add_u32 v1, v1, v2, s[2:3] th:TH_ATOMIC_RETURN scope:SCOPE_SYS cfs:CFS_32B",
            ".LBB15_2:", "s_or_b32 exec_lo, exec_lo, s5", "s_wait_loadcnt 0x0",
            "global_store_b32 v1, v0, s[0:1]", "s_endpgm",
        ]
        self.assertEqual(verifier.cfs_rmw(ir, ops), ("cfs_policy", 3, 3, 1, 409))
        with self.assertRaisesRegex(ValueError, "global wait"):
            verifier.cfs_rmw(ir, ops[:3] + ops[4:])

    def test_cfs_intrinsic(self):
        text = """; RUN: llc -global-isel=0 -mtriple=amdgpu13.10 < %s | FileCheck %s
; RUN: llc -global-isel=1 -mtriple=amdgpu13.10 < %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(1) %out, <4 x i32> %src, i32 %off, i32 %soff) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: buffer_atomic_add_u32 v1, v2, s[8:11], s3 offen th:TH_ATOMIC_RETURN cfs:CFS_128B
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: global_store_b32 v0, v1, s[0:1]
; CHECK-NEXT: s_endpgm
  %v = call i32 @llvm.amdgcn.raw.buffer.atomic.add.i32(i32 1, <4 x i32> %src, i32 %off, i32 %soff, i32 128)
  store i32 %v, ptr addrspace(1) %out
  ret void
}"""
        asm = checked_assembly(text, "amdgpu13.10-unknown-unknown-unknown-gfx1310")
        good, bad = verifier.cases("", text, lambda line: [asm if line == 1 else asm.replace("128B", "32B")])
        self.assertEqual(good[2], "cfs_intrinsic")
        self.assertIsNone(bad[3])
        self.check_proofs(
            [good[3][-1]],
            [
                next(verifier.cases("", text.replace("i32 128)", "i32 256)")))[3][-1],
                next(verifier.cases("", text.replace(" th:TH_ATOMIC_RETURN", "")))[3][-1],
            ],
        )
        for invalid in (
            text.replace("i32 128)", "i32 129)"),
            text.replace("buffer_atomic_add_u32", "buffer_load_b32"),
            text.replace("offen", "offen scope:SCOPE_SYS"),
            text.replace(" cfs:CFS_128B", "").replace("s[0:1]", "s[0:1] cfs:CFS_128B"),
        ):
            self.assertTrue(all(row[3] is None for row in verifier.cases("", invalid)))

    def test_cfs_async_load(self):
        call = (
            "call void @llvm.amdgcn.global.load.async.to.lds.b32("
            "ptr addrspace(1) %p, ptr addrspace(3) @lds, i32 0, i32 384)"
        )
        ops = ["global_load_async_to_lds_b32 v0, v0, s[0:1] cfs:CFS_32B", "s_endpgm"]

        def policy(inst):
            return verifier.cfs_intrinsic(["define", inst, "ret void", "}"], ops)

        self.assertEqual(policy(call), ("cfs_policy", 3, 0, 0, 384))
        metadata = ", !amdgpu.cfs !{i32 3}"
        self.assertEqual(policy(call.replace("384", "0") + metadata), policy(call))
        with self.assertRaisesRegex(ValueError, "policy"):
            policy(call + metadata)

    def test_cfs_pair(self):
        text = """; RUN: llc -mtriple=amdgpu13.10 -verify-machineinstrs < %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(7) %in, ptr addrspace(7) %out) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: buffer_load_b32 v0, v0, s[8:11], null offen cfs:CFS_128B
; CHECK-NEXT: v_mov_b32_e32 v1, s0
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: buffer_store_b32 v0, v1, s[4:7], null offen cfs:CFS_32B
; CHECK-NEXT: s_endpgm
  %val = load atomic i32, ptr addrspace(7) %in monotonic, align 4, !amdgpu.cfs !{i32 1}
  store atomic i32 %val, ptr addrspace(7) %out monotonic, align 4, !amdgpu.cfs !{i32 3}
  ret void
}"""

        def proof(source):
            asm = checked_assembly(source, "amdgpu13.10-unknown-unknown-unknown-gfx1310")
            (row,) = verifier.cases("", source, lambda line: [asm])
            self.assertEqual(row[2], "cfs_pair")
            self.assertIsNotNone(row[3], row[4])
            (changed,) = verifier.cases("", source, lambda line: [asm.replace("v1,", "v3,")])
            self.assertIsNone(changed[3])
            return row[3][-1]

        self.check_proofs(
            [proof(text)],
            [
                proof(text.replace("128B", "32B")),
                proof(text.replace("32B", "64B")),
                proof(text.replace("128B", "64B").replace("32B", "128B").replace("64B", "32B")),
            ],
        )
        for bad in (
            text.replace("v1, s0", "v0, s0"),
            text.replace("store_b32 v0", "store_b32 v1"),
            text.replace("s_wait_loadcnt 0x0", "s_wait_loadcnt 0x1"),
            text.replace("store atomic i32 %val", "store atomic i32 0"),
            text.replace("monotonic", "acquire", 1),
            text.replace("buffer_load", "global_load"),
        ):
            self.assertIsNone(next(verifier.cases("", bad))[3])

    def test_cfs_image_pair(self):
        text = """; RUN: llc -mtriple=amdgpu13.10 < %s | FileCheck %s
define amdgpu_kernel void @f(<8 x i32> inreg %src, i32 %s) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: image_load v0, v0, s[0:7] dmask:0x1 dim:SQ_RSRC_IMG_1D cfs:CFS_128B
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: image_store v0, v1, s[0:7] dmask:0x1 dim:SQ_RSRC_IMG_1D cfs:CFS_64B
; CHECK-NEXT: s_endpgm
  %v = call float @llvm.amdgcn.image.load.1d.f32.i32(i32 1, i32 %s, <8 x i32> %src, i32 0, i32 0), !amdgpu.cfs !{i32 1}
  call void @llvm.amdgcn.image.store.1d.f32.i32(float %v, i32 1, i32 0, <8 x i32> %src, i32 0, i32 0), !amdgpu.cfs !{i32 2}
  ret void
}"""
        (row,) = verifier.cases("", text)
        self.assertEqual(row[3][-1], ("cfs_pair", 1, 2, 128, 64))
        for bad in (
            text.replace("image_store v0", "image_store v1"),
            text.replace("s[0:7]", "s[8:15]", 1),
            text.replace("i32 0, i32 0)", "i32 0, i32 256)", 1),
            text.replace("IMG_1D", "IMG_2D"),
            text.replace("dmask:0x1", "dmask:0x3"),
            text.replace("s_wait_loadcnt", "s_wait_samplecnt"),
        ):
            self.assertIsNone(next(verifier.cases("", bad))[3])

    def test_global_cfs(self):
        load = """; RUN: llc -mtriple=amdgpu13.10 < %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(1) %in, ptr addrspace(1) %out) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %entry
; CHECK-NEXT: global_load_b32 v1, v0, s[0:1] scope:SCOPE_SYS cfs:CFS_64B
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: global_store_b32 v0, v1, s[2:3]
; CHECK-NEXT: s_endpgm
entry:
  %val = load volatile i32, ptr addrspace(1) %in, align 4, !amdgpu.cfs !{i32 2}
  store i32 %val, ptr addrspace(1) %out, align 4
  ret void
}"""
        store = load.replace(
            "@f(ptr addrspace(1) %in,", "@f(i32 %val,"
        ).replace(
            "%val = load volatile i32, ptr addrspace(1) %in",
            "store volatile i32 %val, ptr addrspace(1) %out",
        ).replace("  store i32 %val, ptr addrspace(1) %out, align 4\n", "")
        store = store.replace("global_load", "global_store").replace(
            "s_wait_loadcnt 0x0\n; CHECK-NEXT: global_store_b32 v0, v1, s[2:3]", "s_wait_storecnt 0x0"
        )
        atomic = load.replace("%out) {", "%out, i32 %x) {").replace(
            "load volatile i32, ptr addrspace(1) %in, align 4",
            'atomicrmw add ptr addrspace(1) %in, i32 %x syncscope("agent") acquire',
        ).replace(
            "global_load_b32 v1, v0, s[0:1] scope:SCOPE_SYS",
            "global_atomic_add_u32 v1, v0, v2, s[0:1] th:TH_ATOMIC_RETURN scope:SCOPE_DEV",
        ).replace(
            "s_wait_loadcnt 0x0",
            "s_wait_loadcnt 0x0\n; CHECK-NEXT: global_inv scope:SCOPE_DEV\n; CHECK-NEXT: s_wait_loadcnt 0x0",
        )

        def proof(text):
            asm = checked_assembly(text, "amdgpu13.10-unknown-unknown-unknown-gfx1310")
            (row,) = verifier.cases("", text, lambda line: [asm])
            self.assertEqual(row[2], "global_cfs")
            self.assertIsNotNone(row[3], row[4])
            (missing,) = verifier.cases("", text, lambda line: [asm.replace(" cfs:CFS_64B", "")])
            self.assertIsNone(missing[3])
            return row[3][-1]

        acquire = atomic.replace(
            'atomicrmw add ptr addrspace(1) %in, i32 %x syncscope("agent") acquire',
            'load atomic i32, ptr addrspace(1) %in syncscope("agent") acquire, align 4',
        ).replace(
            "global_atomic_add_u32 v1, v0, v2, s[0:1] th:TH_ATOMIC_RETURN",
            "global_load_b32 v1, v0, s[0:1]",
        )
        self.assertEqual(proof(load), proof(store))
        self.assertEqual(proof(acquire), proof(acquire.replace("acquire", "seq_cst")))
        self.check_proofs(
            [proof(load), proof(atomic), proof(acquire)],
            [
                proof(load.replace("!{i32 2}", "!{i32 1}")),
                proof(store.replace("SCOPE_SYS", "SCOPE_DEV")),
                proof(atomic.replace(" th:TH_ATOMIC_RETURN", "")),
                proof(acquire.replace(" scope:", " th:TH_ATOMIC_RETURN scope:", 1)),
                proof(acquire.replace("SCOPE_DEV", "SCOPE_SYS", 1)),
            ],
        )
        for bad in (
            load.replace(" cfs:CFS_64B", "").replace("s[2:3]", "s[2:3] cfs:CFS_64B"),
            store.replace("s_wait_storecnt 0x0", "s_wait_storecnt 0x1"),
            atomic.replace("global_inv scope:SCOPE_DEV", "global_inv scope:SCOPE_SYS"),
            acquire.replace("acquire", "monotonic"),
            acquire.replace('syncscope("agent")', 'syncscope("workgroup")'),
            acquire.replace("; CHECK-NEXT: global_inv scope:SCOPE_DEV\n", ""),
            acquire.replace("s_wait_loadcnt 0x0", "s_wait_loadcnt 0x1"),
        ):
            (row,) = verifier.cases("", bad)
            self.assertIsNone(row[3])

    def test_cfs_dataflow(self):
        def kernel(dst, policy=256, size=64):
            return f"""; RUN: llc -global-isel=1 -mtriple=amdgpu13.10 < %s | FileCheck %s
define amdgpu_kernel void @f(<4 x i32> %src, i32 %off) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b128 s[{dst}:{dst + 3}], s[4:5], 0x34 nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: buffer_load_b32 v0, v0, s[{dst}:{dst + 3}], null offen cfs:CFS_{size}B
; CHECK-NEXT: s_endpgm
  %v = call i32 @llvm.amdgcn.raw.buffer.load.i32(<4 x i32> %src, i32 %off, i32 0, i32 {policy})
  ret void
}}"""

        (row,) = verifier.cases(kernel(0), kernel(8))
        self.assertEqual(row[2], "cfs_flow")
        self.check_proofs([row[3][-1]], [])
        for after in [kernel(8, 128), kernel(8, size=32)]:
            (row,) = verifier.cases(kernel(0), after)
            self.assertIn("CFS policy", row[4])

        load = "%x = load i32, ptr addrspace(7) %a, !amdgpu.cfs !{i32 1}"
        store = "store i32 %x, ptr addrspace(7) %b, !amdgpu.cfs !{i32 3}"
        ops = [
            "buffer_load_b32 v0, v0, s[8:11], null offen cfs:CFS_128B",
            "s_wait_loadcnt 0x0",
            "buffer_store_b32 v0, v1, s[12:15], null offen cfs:CFS_32B",
            "s_endpgm",
        ]
        verifier.cfs_dataflow([load, store], ops, ops)
        with self.assertRaisesRegex(ValueError, "CFS policy"):
            verifier.cfs_dataflow([load, store.replace("i32 3", "i32 1")], ops, ops)

    def test_bf16_insert_flow(self):
        def kernel(dst, use, half="h"):
            return f"""; RUN: llc -mtriple=amdgpu12.50-amd-amdhsa -mattr=+real-true16 < %s | FileCheck %s
define amdgpu_kernel void @f(<4 x bfloat> %v, bfloat %x) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b128 s[0:3], s[4:5], 0x0 nv
; CHECK-NEXT: s_wait_xcnt 0x0
; CHECK-NEXT: s_load_b32 s{dst}, s[4:5], 0x10 nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: global_load_b64 v[0:1], v2, s[2:3] scale_offset
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: v_mov_b16_e32 v0.{half}, s{use}
; CHECK-NEXT: global_store_b64 v2, v[0:1], s[0:1] scale_offset
; CHECK-NEXT: s_endpgm
  %r = insertelement <4 x bfloat> %v, bfloat %x, i32 1
  ret void
}}"""

        wait = "; CHECK-NEXT: s_wait_xcnt 0x0\n"

        def compare(after):
            (row,) = verifier.cases(kernel(4, 4), after.replace(wait, ""))
            self.assertEqual(row[2], "bf16_insert")
            return row[3]

        self.check_proofs([], [compare(kernel(4, 4))[-1]])
        self.assertIsNone(compare(kernel(6, 6, "l")))

        def dynamic(index, high):
            return [
                f"s_lshl_b32 s2, s{index}, 4",
                "s_lshl_b64 s[2:3], 0xffff, s2",
                f"v_bfi_b32 v1, s{high}, s6, v1",
                "v_bfi_b32 v0, s2, s6, v0",
                "s_endpgm",
            ]

        self.check_proofs(
            [compare(kernel(6, 6))[-1]],
            [
                compare(kernel(6, 4))[-1],
                verifier.kernel_dataflow(dynamic(7, 3), dynamic(5, 3))[-1],
                verifier.kernel_dataflow(dynamic(7, 3), dynamic(7, 2))[-1],
            ],
        )

    def test_minmax_flow(self):
        def kernel(dst, flag):
            return f"""; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_kernel void @f(i64 %a, i64 %b) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: v_cmp_lt_u64_e64 s{dst}, s[2:3], s[6:7]
; CHECK-NEXT: s_cmp_lg_u32 s{flag}, 0
; CHECK-NEXT: s_cselect_b32 s2, s2, s6
; CHECK-NEXT: s_endpgm
  %cmp = icmp ult i64 %a, %b
  ret void
}}"""

        def compare(flag):
            (row,) = verifier.cases(kernel(4, 4), kernel(8, flag))
            self.assertEqual(row[2], "minmax_flow")
            return row[3][-1]

        mins = ["s_min_u32 s2, s9, s17", "s_min_u32 s3, s8, s16"]
        tail = ["v_mov_b32_e32 v0, s2", "s_endpgm"]
        reordered = verifier.kernel_dataflow(mins + tail, mins[::-1] + tail)
        self.check_proofs([compare(8), reordered[-1]], [compare(4)])
        for seq in [
            [mins[0], "s_min_u32 s9, s8, s16"],
            mins + ["s_cselect_b32 s0, s2, s3"],
        ]:
            before = seq.copy()
            verifier.order_minima(seq)
            self.assertEqual(seq, before)

        ops = [
            "global_load_b32 v0, v0, s[0:1] scale_offset",
            "s_load_b128 s[0:3], s[4:5], 0x24 nv",
            "s_wait_kmcnt 0x0",
            "s_wait_loadcnt 0x0",
            "v_max3_num_f16 v0.l, v0.l, v0.h, v1.l",
            "s_endpgm",
        ]
        self.check_proofs([], [verifier.kernel_dataflow(ops, ops)[-1]])
        ops.insert(1, "s_wait_xcnt 0x0")
        with self.assertRaisesRegex(ValueError, "different kernel operations"):
            verifier.kernel_dataflow(ops, [x.replace("v0.h", "v0.l") for x in ops])

    def test_kernel_ds_waits(self):
        def trace(wait, use, address="s_wait_xcnt 0x0"):
            ops = [
                "global_prefetch_b8 v0, s[6:7] scope:SCOPE_SE",
                address,
                "s_mov_b32 s7, 0",
                "ds_add_rtn_u64 v[2:3], v0, v[2:3]",
                wait,
                use,
                "s_endpgm",
            ]
            return verifier.arithmetic_dataflow(ops, ops, True)[-1]

        read = "v_readfirstlane_b32 s1, v3"
        done = "s_wait_dscnt 0x0"
        both = "s_wait_loadcnt_dscnt 0x0"
        good = trace(done, read)
        theorem = verifier.theorem("checkBoth", good)
        self.assertIn("safeDsWait", theorem)
        self.assertIn("safeXWait", theorem)
        self.check_proofs(
            [good, trace(both, "v_mov_b32_e32 v2, 0")],
            [
                trace("s_wait_loadcnt 0x0", read),
                trace("s_wait_xcnt 0x0", "v_mov_b32_e32 v2, 0"),
                trace(done, read, "s_wait_kmcnt 0x0"),
            ],
        )
        with self.assertRaisesRegex(ValueError, "invalid vector load"):
            ops = ["ds_load_b64 v[0:2], v3", "s_endpgm"]
            verifier.kernel_dataflow(ops, ops)

    def test_cfs_image_waits(self):
        load = "image_load v0, v0, s[0:7] dmask:0x1 dim:SQ_RSRC_IMG_1D cfs:CFS_128B"
        gather = (
            "image_gather4 v[4:7], [v4, v5], s[8:15], s[0:3] "
            "dmask:0x1 dim:SQ_RSRC_IMG_2D cfs:CFS_64B"
        )
        store = "image_store v0, v1, s[0:7] dmask:0x1 dim:SQ_RSRC_IMG_1D cfs:CFS_32B"
        use = "v_readfirstlane_b32 s1, v7"
        vm, sample = "s_wait_loadcnt 0x0", "s_wait_samplecnt 0x0"
        self.check_load_waits(
            [[load, gather, vm, store, sample, use], [load, gather, sample, use, vm, store]],
            [
                [load, gather, sample, store],
                [load, gather, vm, use],
                [load, gather, "s_wait_loadcnt_dscnt 0x0", "v_mov_b32_e32 v5, 0"],
                [load, gather, "s_wait_xcnt 0x0", gather],
            ],
        )
        with self.assertRaisesRegex(ValueError, "invalid vector load"):
            verifier.load_events([gather.replace("4:7", "4:6")], partial=True)
        for op in (load + " tfe", load.replace("0x1", "0x3")):
            with self.assertRaisesRegex(ValueError, "unsupported image result"):
                verifier.load_events([op], partial=True)

    def test_flat_load_waits(self):
        load = "flat_load_b128 v[0:3], v[0:1]"
        read = "v_readfirstlane_b32 s1, v3"
        write = "v_mov_b32_e32 v2, 0"
        vm = "s_wait_loadcnt 0x0"
        ds = "s_wait_dscnt 0x0"
        self.check_load_waits(
            [[load, *waits, read, write] for waits in ([vm, ds], [ds, vm], ["s_wait_loadcnt_dscnt 0x0"])],
            [
                [load, vm, read],
                [load, ds, write],
                [load, ds, "s_wait_loadcnt 0x1", read],
                [load, vm, "flat_load_b128 v[4:7], v[4:5]", ds, "v_mov_b32_e32 v7, 0"],
            ],
        )
        with self.assertRaisesRegex(ValueError, "invalid vector load"):
            verifier.load_events([load.replace("0:3", "0:2")], partial=True)

    def test_buffer_format_ordering(self):
        raw = "buffer_load_b32 v1, v8, s[0:3], s7 offen cfs:CFS_128B"
        fmt = "buffer_load_format_x v0, v8, s[0:3], s7 offen cfs:CFS_128B"
        partial = "s_wait_loadcnt 0x1"
        done = "s_wait_loadcnt 0x0"
        good, bad = [], []
        for first, other, reg in ((raw, fmt, "v1"), (fmt, raw, "v0")):
            read = "v_readfirstlane_b32 s7, " + reg
            bad.append([first, other, partial, read])
            good.append([first, other, done, read])
            good.append([first, first.replace(reg, "v2"), partial, read])
        self.check_load_waits(good, bad)

    def test_kernel_load_readiness(self):
        first = "global_load_b128 v[0:3], v8, s[2:3]"
        last = "global_load_b128 v[4:7], v8, s[2:3] offset:16"
        buf = "buffer_load_b64 v[4:5], off, s[0:3], null"
        xyz = "tbuffer_load_format_xyz v[4:6], v8, s[0:3], s7 format:78 offen"
        partial = "s_wait_loadcnt 0x1"
        read = "v_mov_b16_e32 v3.h, s9"
        early = "v_dual_mov_b32 v8, s4 :: v_dual_mov_b32 v5, s5"
        self.check_load_waits(
            [
                [first, last, partial, read, wait, early]
                for wait in ("s_wait_loadcnt 0x0", "s_wait_loadcnt_dscnt 0x0")
            ],
            [
                [first, last, partial, early],
                [first, buf, partial, read],
                [first, partial, read],
                [first, "s_wait_xcnt 0x0", read],
                [first, first],
                [buf, early],
                [xyz, "v_readfirstlane_b32 s2, v6"],
            ],
        )
        with self.assertRaisesRegex(ValueError, "invalid vector load"):
            verifier.load_events([first.replace("0:3", "0:2")], partial=True)

    def test_vector_load_readiness(self):
        load = "global_load_b64 v[2:3], v2, s[0:1]"
        use = "v_readfirstlane_b32 s3, v3"

        def proof(ops):
            a, b = [[*ops, f"s_mov_b32 s{reg}, 0", "s_endpgm"] for reg in (10, 11)]
            return verifier.scalar_rename(a, b)[-1]

        bad = []
        for wait in ([], ["s_wait_xcnt 0x0"], ["s_wait_kmcnt 0x0"], ["s_wait_loadcnt 0x1"]):
            for op in (
                use,
                "v_mov_b16_e32 v2.l, s6",
                "v_dual_mov_b32 v0, s4 :: v_dual_mov_b32 v3, s5",
                "global_load_b32 v2, v0, s[0:1]",
                "global_load_u16 v0, v[2:3], off scope:SCOPE_SYS",
                "global_store_b128 v4, v[0:3], s[6:7]",
            ):
                bad.append(proof([load, *wait, op]))
        bad.append(proof([load, "global_load_b32 v4, v0, s[0:1]", "s_wait_loadcnt 0x1", use]))
        good = [
            proof([load, "v_mov_b32_e32 v0, 0", wait, use])
            for wait in ("s_wait_loadcnt 0x0", "s_wait_loadcnt_dscnt 0x0")
        ]
        self.check_proofs(good, list(dict.fromkeys(bad)))
        for op in ("global_load_b64 v[0:2], v4, s[0:1]", "global_load_u8 v256, v1, s[0:1] nv"):
            with self.assertRaisesRegex(ValueError, "invalid vector load"):
                proof([op])

    def test_scalar_load_readiness(self):
        load = "s_load_b128 s[8:11], s[4:5], 0x24 nv"
        use = "v_mov_b32_e32 v0, s11"
        ready = "s_wait_kmcnt 0x0"
        for wait in ([], ["s_wait_xcnt 0x0"], ["s_wait_kmcnt 0x1"]):
            for op in (
                use,
                "s_mov_b32 s10, 0",
                "s_load_b32 s12, s[8:9], 0x0 nv",
                "s_bfe_i64 s[0:1], s[10:11], 0x10000",
            ):
                with self.assertRaisesRegex(ValueError, "pending scalar load"):
                    verifier.scalar_trace([load, *wait, op, "s_endpgm"])
        buffer = "s_buffer_load_b64 s[0:1], s[0:3], s4 offset:0x0 nv"
        add = "s_add_f32 s0, s0, s1"
        with self.assertRaisesRegex(ValueError, "pending scalar load"):
            verifier.scalar_trace([buffer, add], shader=True)
        verifier.scalar_trace([buffer, ready, add], shader=True)
        verifier.scalar_trace([load, "s_mov_b32 s12, 0", ready, use, "s_endpgm"])

    def test_rename_address_capture(self):
        def compare(issue, wait, conflict=5, reverse=False, shader=False):
            def kernel(reg):
                return [
                    issue,
                    *wait,
                    f"s_mov_b32 s{reg}, 0",
                    f"v_mov_b32_e32 v0, s{reg}",
                    *([] if shader else ["s_endpgm"]),
                ]

            left, right = kernel(7), kernel(conflict)
            if reverse:
                left, right = right, left
            return verifier.scalar_rename(left, right, shader=shader, xcnt=True)[-1]

        load = "s_load_b32 s0, s[4:5], 0x0 nv"
        store = "global_store_b32 v0, v1, s[4:5]"
        prefetch = "global_prefetch_b8 v0, s[4:5] scope:SCOPE_SE"
        zero = ["s_wait_xcnt 0x0"]
        km = ["s_wait_kmcnt 0x0"]
        self.check_proofs(
            [
                compare(load, zero),
                compare(load, km),
                compare(store, ["s_wait_storecnt 0x0"]),
                compare(prefetch, zero),
                compare(prefetch, [load, *km]),
                compare(prefetch, ["global_store_b32 v0, v1, s[2:3]", "s_wait_xcnt 0x1"]),
            ],
            [
                compare(load, []),
                compare(load, [], reverse=True),
                compare(load, ["s_wait_xcnt 0x1"]),
                compare("global_load_b32 v2, v1, s[4:5]", km),
                compare(store, ["s_wait_loadcnt 0x0"]),
                compare(prefetch, []),
                compare(prefetch, ["s_wait_xcnt 0x1"]),
                compare(prefetch, ["s_wait_loadcnt 0x0"]),
                compare(prefetch, ["s_wait_storecnt 0x0"]),
                compare("s_buffer_load_b64 s[0:1], s[8:11], s5 offset:0x0 nv", [], 11, shader=True),
            ],
        )

    def test_constant_load_rename(self):
        def kernel(first, src):
            return f"""; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(4) %in) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b512 s[{first}:{first + 15}], s[4:5], 0x0 nv
; CHECK-NEXT: s_mov_b32 s40, 0
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: s_bfe_u32 s41, s{src}, 0x10001
; CHECK-NEXT: v_mov_b32_e32 v0, s41
; CHECK-NEXT: global_store_b32 v1, v0, s[0:1]
; CHECK-NEXT: s_endpgm
  %ld = load <16 x i32>, ptr addrspace(4) %in
  ret void
}}"""

        def compare(src):
            (row,) = verifier.cases(kernel(8, 12), kernel(24, src))
            self.assertEqual(row[2], "sgpr_rename")
            return row[3][-1]

        # Word four of a wide load must be distinct from the next definition.
        self.check_proofs([compare(28)], [compare(40), compare(29)])
        with self.assertRaisesRegex(ValueError, "scalar dataflow"):
            verifier.scalar_trace(["s_load_b512 s[8:15], s[4:5], 0x0 nv", "s_endpgm"])

        extract = "s_bfe_i64 s[8:9], s[4:5], 0x10000"
        _, steps, _ = verifier.scalar_trace([extract, "s_endpgm"])
        self.assertEqual(steps[0][0], (4,))
        with self.assertRaisesRegex(ValueError, "scalar dataflow"):
            verifier.scalar_trace([extract.replace("0x10000", "0x10020"), "s_endpgm"])

    def test_atomic_offset_reuse(self):
        def kernel(offset, use):
            return f"""; RUN: llc -mtriple=amdgpu13.10 < %s | FileCheck %s
define amdgpu_kernel void @f() {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b256 s[0:7], s[4:5], 0x24 nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: v_dual_mov_b32 v0, s4 :: v_dual_mov_b32 v1, s5
; CHECK-NEXT: s_mov_b32 s{offset}, 4
; CHECK-NEXT: buffer_atomic_min_num_f32 v0, v1, s[0:3], s{use} offen th:TH_ATOMIC_NT_RETURN
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: ds_store_b32 v2, v0
; CHECK-NEXT: s_endpgm
  ret void
}}"""

        def compare(after):
            (row,) = verifier.cases(kernel(4, 4), after)
            self.assertEqual(row[2], "atomic_flow")
            return row[3]

        good = kernel(8, 8)
        self.check_proofs(
            [compare(good)[-1]],
            [compare(kernel(8, 4))[-1], compare(kernel(2, 2))[-1]],
        )
        self.assertIsNone(compare(good.replace("ds_store_b32 v2", "ds_store_b32 v1")))

    def test_product_load_addresses(self):
        def kernel(dst, addr):
            return f"""; RUN: llc -mtriple=amdgpu13.10 -mattr=-flat-for-global < %s | FileCheck %s
define amdgpu_kernel void @f(i64 %a, i64 %b) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b128 s[0:3], s[4:5], 0x24 nv
; CHECK-NEXT: s_load_b64 {dst}, s[4:5], 0x34 nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: global_load_b32 v1, v0, s[2:3]
; CHECK-NEXT: global_load_b32 v2, v0, {addr}
; CHECK-NEXT: s_mov_b32 s2, -1
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: v_mul_lo_u32 v1, v2, v1
; CHECK-NEXT: buffer_store_b32 v1, off, s[0:3], null
; CHECK-NEXT: s_endpgm
  %m = mul i64 %a, %b
  ret void
}}"""

        old = kernel("s[4:5]", "s[4:5]")

        def compare(new):
            (row,) = verifier.cases(old, new)
            self.assertEqual(row[2], "sgpr_rename")
            return row[3]

        new = kernel("s[6:7]", "s[6:7]")
        self.check_proofs(
            [compare(new)[-1]],
            [
                compare(kernel("s[6:7]", "s[4:5]"))[-1],
                compare(new.replace("off, s[0:3]", "off, s[4:7]"))[-1],
            ],
        )
        self.assertIsNone(compare(new.replace("v2, v0,", "v2, v1,")))

    def test_scalar_product_dispatch(self):
        def kernel(pair):
            return f"""; RUN: llc -mtriple=amdgpu13.10 -mattr=-flat-for-global < %s | FileCheck %s
define amdgpu_kernel void @f(i64 %a, i64 %b) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_mul_u64 {pair}, s[0:1], s[2:3]
; CHECK-NEXT: v_mov_b64_e32 v[0:1], {pair}
; CHECK-NEXT: buffer_store_b64 v[0:1], off, s[8:11], null
; CHECK-NEXT: s_endpgm
  %m = mul i64 %a, %b
  ret void
}}"""

        (row,) = verifier.cases(kernel("s[4:5]"), kernel("s[6:7]"))
        self.assertEqual(row[2], "arithmetic_flow")
        self.assertIsNotNone(row[3])

    def test_branch_index(self):
        def kernel(pair, index, save):
            ops = [
                "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
                "s_mov_b64 s[64:65], 0",
                "v_nop",
                "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
                f"s_load_b64 {pair}, s[4:5], 0x24 nv",
                *index,
                "s_wait_kmcnt 0x0",
                f"global_load_b32 v2, v3, {pair} scale_offset scope:SCOPE_SYS",
                "s_wait_loadcnt 0x0",
                f"v_add_nc_u64_e32 v[0:1], {pair}, v[0:1]",
                *save,
                "v_cmpx_ne_u32_e32 0, v2",
                "s_cbranch_execnz .LBB0_1",
                ".LBB0_1:",
                "s_or_b32 exec_lo, exec_lo, s0",
                "global_store_b32 v[0:1], v2, off scope:SCOPE_SYS",
                "s_wait_storecnt 0x0",
                "s_endpgm",
            ]
            return """; RUN: llc -mtriple=amdgpu12.50 -amdgpu-s-branch-bits=4 < %s | FileCheck %s
; RUN: llc -mtriple=amdgpu12.50 -amdgpu-s-branch-bits=4 -amdgpu-long-branch-factor=0 -o %t.o -filetype=obj %s
; RUN: llvm-readobj -r %t.o | FileCheck --check-prefix=OBJ %s

; OBJ:       Relocations [
; OBJ-NEXT: ]
define amdgpu_kernel void @f() {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
""" + "".join(f"; CHECK-NEXT: {op}\n" for op in ops) + "  ret void\n}"

        save = "s_mov_b32 s0, exec_lo"
        old = kernel("s[0:1]", [
            "v_and_b32_e32 v3, 0x3ff, v0",
            "v_dual_mov_b32 v1, 0 :: v_dual_lshlrev_b32 v0, 2, v3",
        ], [save])
        new = kernel("s[2:3]", [
            "s_mov_b32 s0, 0x3ff",
            "v_dual_mov_b32 v1, 0 :: v_dual_bitop2_b32 v3, s0, v0 bitop3:0x40",
            save,
            "v_lshlrev_b32_e32 v0, 2, v3",
        ], [])

        def proof(text):
            (row,) = verifier.cases(old, text)
            self.assertEqual(row[2], "branch_index")
            return row[3]

        self.check_proofs([proof(new)[-1]], [proof(new.replace("0x3ff", "0xff"))[-1]])
        for bad in (new.replace("s[2:3]", "s[0:1]"), new.replace(save, "s_mov_b32 s0, 0"),
                    new.replace("execnz .LBB0_1", "execnz .LBB0_2")):
            self.assertIsNone(proof(bad))
        with self.assertRaisesRegex(ValueError, "RUN"):
            proof(new.replace("Relocations", "Symbols"))

    def test_cluster_address(self):
        old = """; RUN: opt -mtriple=amdgpu-amd-amdhsa -passes=amdgpu-attributor %s -o %t.bc
; RUN: llc -mtriple=amdgpu12.50 %t.bc -o - | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(1) %out) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b64 s[2:3], s[0:1], 0x24 nv
; CHECK-NEXT: s_wait_xcnt 0x0
; CHECK-NEXT: s_lshr_b32 s0, ttmp7, 16
; CHECK-NEXT: v_dual_mov_b32 v0, 0 :: v_dual_mov_b32 v1, s0
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: global_store_b32 v0, v1, s[2:3]
; CHECK-NEXT: s_endpgm
  %id = call i32 @llvm.amdgcn.cluster.id.z()
  store i32 %id, ptr addrspace(1) %out
  ret void
}"""
        early = old.replace("; CHECK-NEXT: s_wait_xcnt 0x0\n", "")
        new = early.replace("s0", "s4")
        (row,) = verifier.cases(old, new)
        self.assertEqual(row[1:3], (2, "cluster_flow"))
        self.assertIsNotNone(row[3])
        (unsafe,) = verifier.cases(old, early)
        self.check_proofs([row[3][-1]], [unsafe[3][-1]])
        for bad, reason in [
            (new.replace("v1, s4", "v1, s0"), "different arithmetic inputs"),
            (new.replace("; CHECK-NEXT: s_wait_kmcnt 0x0\n", ""), "pending scalar load"),
        ]:
            (row,) = verifier.cases(old, bad)
            self.assertEqual(row[-1], reason)
        with self.assertRaisesRegex(ValueError, "Attributor"):
            list(verifier.cases(old, new.replace("id.z", "id.y")))

    def test_fp64_dag_output(self):
        ir = """; RUN: llc -global-isel=0 -mtriple=amdgpu12.51 < %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(1) %p) {
; CHECK-LABEL: f:
; CHECK-DAG: global_load_b128
  %x = load <32 x double>, ptr addrspace(1) %p
  %y = fsub <32 x double> <ZEROS>, %x
  store <32 x double> %y, ptr addrspace(1) %p
  ret void
}
"""
        ir = ir.replace("ZEROS", ", ".join(["double -0.0"] * 32))
        asm = """.amd_amdgpu_isa "amdgpu12.51-unknown-unknown-unknown-gfx1251"
f:
s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1
s_mov_b64 s[64:65], 0
v_nop
global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
s_load_b64 s[0:1], s[4:5], 0x24 nv
v_and_b32_e32 v0, 0x3ff, v0
s_delay_alu instid0(VALU_DEP_1)
v_lshlrev_b32_e32 v56, 8, v0
s_wait_kmcnt 0x0
"""
        for offset in range(0, 256, 16):
            asm += f"""global_load_b128 v[0:3], v56, s[0:1] offset:{offset}
s_wait_loadcnt 0x0
v_xor_b32_e32 v1, 0x80000000, v1
v_xor_b32_e32 v3, 0x80000000, v3
global_store_b128 v56, v[0:3], s[0:1] offset:{offset}
"""
        asm += "s_endpgm\n.Lfunc_end0:\n"

        def ordered(text):
            checks = ["; CHECK: ; %bb.0:"]
            checks.extend("; CHECK-NEXT: " + op for op in text.splitlines()[2:-1])
            return ir.replace("; CHECK-DAG: global_load_b128", "\n".join(checks))

        new = ordered(asm)

        def result(text, head=new):
            row, = verifier.cases(ir, head, lambda _: [asm, text])
            return row[3]

        self.assertIsNone(next(verifier.cases(ir, new))[3])
        self.assertIsNone(result(asm, new.replace("-NEXT:", "-DAG:", 1)))
        x, y = [f"v_xor_b32_e32 v{i}, 0x80000000, v{i}" for i in (1, 3)]
        reordered = asm.replace(f"{x}\n{y}", f"{y}\n{x}", 1)
        self.assertIsNone(result(reordered))
        self.assertIsNone(result(asm.replace("gfx1251", "gfx1250")))
        early = asm.replace("loadcnt 0x0", "loadcnt 0x1", 1)
        (unsafe,) = verifier.cases(ir, new, lambda _: [early, asm])
        self.assertIsNone(result(asm.replace("offset:16", "offset:0", 1)))
        wrong = asm.replace(x, "v_xor_b32_e32 v0, 0x80000000, v0", 1)
        self.check_proofs(
            [result(asm)[-1]],
            [result(early, ordered(early))[-1], unsafe[3][-1], result(wrong, ordered(wrong))[-1]],
        )

    def test_lds_fma(self):
        start = [
            "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
            "s_mov_b64 s[64:65], 0",
            "v_nop",
            "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
            "s_load_b128 s[0:3], s[4:5], 0x24 nv",
            "s_wait_kmcnt 0x0",
            "v_dual_mov_b32 v0, s2 :: v_dual_mov_b32 v2, s3",
        ]
        for v in [4, 6, 8, 10, 0, 2]:
            start.append(f"ds_load_2addr_b32 v[{v}:{v+1}], v{0 if v >= 4 else 2} offset1:1")
        end = [
            "v_pk_fma_f64 v[0:3], v[0:3], v[4:7], v[8:11]",
            "v_mov_b32_e32 v4, 0",
            "v_readfirstlane_b32 s4, v0",
            "v_readfirstlane_b32 s5, v1",
            "v_readfirstlane_b32 s6, v2",
            "v_readfirstlane_b32 s7, v3",
            "v_mov_b64_e32 v[0:1], s[4:5]",
            "v_mov_b64_e32 v[2:3], s[6:7]",
            "global_store_b128 v4, v[0:3], s[0:1]",
            "s_endpgm",
        ]
        old = start + ["s_wait_dscnt 0x0"] + end
        mid = [
            "s_wait_dscnt 0x3",
            "v_readfirstlane_b32 s12, v8",
            "v_readfirstlane_b32 s13, v9",
            "s_wait_dscnt 0x0",
            "v_mov_b64_e32 v[8:9], s[12:13]",
        ]
        good = verifier.lds_fma(old, start + mid + end)[-1]
        unready = []
        for i, wait in [(0, "0x4"), (3, "0x1")]:
            bad = mid.copy()
            bad[i] = "s_wait_dscnt " + wait
            unready.append(verifier.lds_fma(old, start + bad + end)[-1])
        self.check_proofs([good], unready)
        for i, src, dst in [(1, "v8", "v6"), (2, "s13", "s12"), (4, "8:9", "6:7")]:
            bad = mid.copy()
            bad[i] = bad[i].replace(src, dst)
            with self.assertRaises(ValueError):
                verifier.lds_fma(old, start + bad + end)

    def test_division_paths(self):
        def kernel(lo):
            pair = f"s[{lo}:{lo + 1}]"
            return [
                "s_clause 0x1",
                "s_load_b128 s[0:3], s[4:5], 0x24 nv",
                "s_load_b64 s[6:7], s[4:5], 0x34 nv",
                "s_wait_kmcnt 0x0",
                f"s_or_b64 {pair}, s[2:3], s[6:7]",
                f"s_cmp_lg_u32 s{lo + 1}, 0",
                f"s_mov_b32 s{lo + 1}, 0",
                "s_cbranch_scc0 .LBB0_2",
                f"s_fmac_f32 s{lo}, s2, 0xcf800000",
                "s_cvt_u32_f32 s10, s6",
                f"s_mov_b32 s{lo + 1}, s10",
                "s_branch .LBB0_3",
                ".LBB0_2:",
                f"s_add_co_i32 s{lo}, s2, s6",
                ".LBB0_3:",
                f"v_mov_b64_e32 v[0:1], {pair}",
                "v_mov_b32_e32 v2, 0",
                "global_store_b64 v2, v[0:1], s[0:1]",
                "s_endpgm",
            ]

        old, new = kernel(4), kernel(8)
        new[8], new[9] = new[9], new[8]
        self.check_proofs([verifier.division_dataflow(old, new)[-1]], [])
        # The scalar diamond proof does not carry vector load events.
        prefix = ["flat_load_b128 v[0:3], v[0:1]", "v_mov_b32_e32 v2, 0"]
        with self.assertRaisesRegex(ValueError, "unexpected division request"):
            verifier.division_dataflow(prefix + old, prefix + new)
        for i, src, dst in [
            (2, "s[4:5]", "s[0:1]"),
            (5, "s9", "s5"),
            (7, "_2", "_3"),
            (8, "s10", "s8"),
            (9, "s8", "s4"),
            (10, "s9", "s5"),
            (13, "s8", "s4"),
            (15, "s[8:9]", "s[4:5]"),
        ]:
            bad = new.copy()
            bad[i] = bad[i].replace(src, dst)
            with self.assertRaises(ValueError):
                verifier.division_dataflow(old, bad)

    def test_packed_scalar_splat(self):
        def kernel(dst, src):
            return f"""; RUN: llc -global-isel=0 -mtriple=amdgpu12.51 < %s | FileCheck %s
define amdgpu_kernel void @f() {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_mov_b64 s[{dst}:{dst+1}], s[2:3]
; CHECK-NEXT: v_pk_fma_f64 v[0:3], v[0:3], {src}, {src} neg_hi:[0,1,1]
; CHECK-NEXT: global_store_b128 v4, v[0:3], s[0:1] scale_offset
; CHECK-NEXT: s_endpgm
  ret void
}}"""

        old, new = kernel(4, "s[4:7]"), kernel(8, "s[8:11]")
        (row,) = verifier.cases(old, new)
        self.assertEqual(row[2], "packed_scalar")
        self.check_proofs([row[3][-1]], [])
        for bad in (
            kernel(8, "s[8:9]"),
            kernel(8, "s[4:7]"),
            new.replace("s[8:11]", "s[4:7]", 1),
            new.replace("s[2:3]", "s[0:1]"),
            new.replace("neg_hi", "neg_lo"),
        ):
            (row,) = verifier.cases(old, bad)
            self.assertIsNone(row[3])
        for src, dst in [("12.51", "12.50"), ("v_pk_fma_f64", "v_pk_fma_f32")]:
            (row,) = verifier.cases(old.replace(src, dst), new.replace(src, dst))
            self.assertIsNone(row[3])

    def test_indirect_packed_load(self):
        def kernel(addr):
            return [
                f"s_load_b64 {addr}, s[4:5], 0x24 nv",
                "s_wait_kmcnt 0x0",
                f"s_load_b64 s[0:1], {addr}, 0x0",
                "s_wait_kmcnt 0x0",
                "s_mov_b64 s[2:3], s[0:1]",
                "v_pk_fma_f64 v[2:5], s[0:3], 0x40590000, v[2:5]",
                f"global_store_b128 v0, v[2:5], {addr} scale_offset",
                "s_endpgm",
            ]

        old = kernel("s[8:9]")
        new = kernel("s[6:7]")
        self.check_proofs([verifier.arithmetic_dataflow(old, new, True)[-1]], [])
        for i in (2, 6):
            bad = new.copy()
            bad[i] = bad[i].replace("s[6:7]", "s[8:9]")
            with self.assertRaisesRegex(ValueError, "different arithmetic inputs"):
                verifier.arithmetic_dataflow(old, bad, True)
        for i in (1, 3):
            with self.assertRaisesRegex(ValueError, "pending scalar load"):
                verifier.arithmetic_dataflow(old, new[:i] + new[i + 1:], True)
        bad = new[:3] + ["s_mov_b64 s[6:7], 0"] + new[3:]
        self.check_proofs([], [verifier.arithmetic_dataflow(bad, bad, True)[-1]])

    def test_packed_fp64_broadcasts(self):
        def kernel(pair, literal, reverse):
            copies = [
                f"v_mov_b64_e32 v[4:5], {pair}",
                f"v_mov_b64_e32 v[6:7], {literal}",
            ]
            lo, hi = verifier.register_words(pair)
            return [
                "v_max_num_f64_e64 v[4:5], -s[2:3], -s[2:3]",
                f"v_readfirstlane_b32 {lo}, v4",
                f"v_readfirstlane_b32 {hi}, v5",
                f"s_mov_b64 {literal}, 2.0",
                *(reversed(copies) if reverse else copies),
                "v_pk_add_f64 v[0:3], v[0:3], v[4:7]",
                "s_endpgm",
            ]

        old = kernel("s[4:5]", "s[6:7]", True)
        new = kernel("s[8:9]", "s[10:11]", False)
        self.check_proofs([verifier.arithmetic_dataflow(old, new, True)[-1]], [])
        for i, src, dst in [
            (0, "-s[2:3]", "-s[0:1]"),
            (2, "v5", "v4"),
            (3, "2.0", "1.0"),
            (4, "s[8:9]", "s[4:5]"),
            (5, "v[6:7]", "v[5:6]"),
        ]:
            bad = new.copy()
            bad[i] = bad[i].replace(src, dst)
            with self.assertRaises(ValueError):
                verifier.arithmetic_dataflow(old, bad, True)
        overlap = new.copy()
        overlap[5] = overlap[5].replace("v[6:7]", "v[5:6]")
        with self.assertRaises(ValueError):
            verifier.arithmetic_dataflow(overlap, overlap[:4] + overlap[5:3:-1] + overlap[6:], True)

    def test_carry_alias(self):
        def kernel(dst, carry, out):
            return f"""; RUN: llc -stop-after=amdgpu-isel < %s | FileCheck --check-prefix=MIR %s
; RUN: llc -mtriple=amdgpu13.10 < %s | FileCheck %s
define amdgpu_kernel void @f() {{
; MIR-LABEL: name: f
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b64 s[6:7], s[4:5], 0x34 nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: v_add_co_u32 v0, s{dst}, s6, v0
; CHECK-NEXT: v_add_co_ci_u32_e64 v1, s{dst}, s7, 0, s{carry}
; CHECK-NEXT: v_cndmask_b32_e64 v3, 0, 1, s{out}
; CHECK-NEXT: global_store_b8 v2, v3, s[2:3]
; CHECK-NEXT: s_endpgm
  ret void
}}"""

        old = kernel(4, 4, 4)
        new = kernel(6, 6, 6)
        (row,) = verifier.cases(old, new)
        self.assertEqual(row[2], "arithmetic_flow")
        self.check_proofs([row[3][-1]], [])
        for bad in (kernel(6, 4, 6), kernel(6, 6, 4), kernel(7, 7, 7)):
            (row,) = verifier.cases(old, bad)
            self.assertEqual(row[-1], "different arithmetic inputs")
        for bad in (new.replace("name: f", "name: g"), new.replace("-stop-after=amdgpu-isel", "")):
            with self.assertRaisesRegex(ValueError, "label"):
                verifier.parse(bad)

    def test_wide_arithmetic_inputs(self):
        def kernel(dst, high):
            wait = "; CHECK-NEXT: s_wait_xcnt 0x0\n" if dst == 4 else ""
            return f"""; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_kernel void @f() {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b128 s[0:3], s[4:5], 0x24 nv
{wait}; CHECK-NEXT: s_mov_b32 s{dst + 1}, 0
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: s_mov_b32 s{dst}, s2
; CHECK-NEXT: s_mul_u64 s[{dst}:{dst + 1}], s[{dst}:{dst + 1}], 0x50
; CHECK-NEXT: v_dual_mov_b32 v0, s{dst} :: v_dual_mov_b32 v1, s{high}
; CHECK-NEXT: global_store_b64 v2, v[0:1], s[0:1]
; CHECK-NEXT: s_endpgm
  ret void
}}"""

        def compare(before, after):
            (row,) = verifier.cases(before, after)
            self.assertEqual(row[2], "arithmetic_flow")
            return row[3]

        old, new = kernel(4, 5), kernel(6, 7)
        pair = compare(old, new)[-1]
        wrong = new.replace("s7, 0", "s7, 2")
        self.assertIsNone(compare(old, wrong))
        self.assertIsNone(compare(old, kernel(6, 5)))
        unsafe = old.replace("; CHECK-NEXT: s_wait_xcnt 0x0\n", "")
        self.check_proofs([], [compare(unsafe, new)[-1]])
        self.assertIsNone(compare(old, new.replace("0x50", "0x51")))
        bad = verifier.kernel_dataflow(
            ["s_mul_u64 s[0:1], s[0:1], s[2:3]", "s_endpgm"],
            ["s_mul_u64 s[0:1], s[0:1], s[4:5]", "s_endpgm"],
        )
        self.check_proofs([pair], [bad[-1]])

    def test_independent_partial_products(self):
        lo = "s_mul_u64 s[0:1], s[0:1], s[10:11]"
        hi = "s_mul_u64 s[2:3], s[2:3], s[8:9]"
        add = "s_add_nc_u64 s[4:5], s[6:7], s[12:13]"
        tail = ["s_add_nc_u64 s[0:1], s[2:3], s[0:1]", "s_endpgm"]
        good = verifier.arithmetic_dataflow(
            [hi, add, lo] + tail, [lo, add, hi] + tail, True
        )
        ops = [hi, add, lo, hi]
        verifier.order_partial_products(ops)
        self.assertEqual(ops, [lo, hi, add, hi])
        self.check_proofs([good[-1]], [])
        for hazard in [
            add.replace("s[4:5]", "s[10:11]"),
            add.replace("s[4:5]", "s[0:1]"),
            add.replace("s[6:7]", "s[0:1]"),
        ]:
            with self.assertRaises(ValueError):
                verifier.arithmetic_dataflow(
                    [hi, hazard, lo] + tail, [hi, lo, hazard] + tail, True
                )

    def test_wide_xor_shift(self):
        def ops(lo, word):
            pair = f"s[{lo}:{lo + 1}]"
            return [
                f"s_xor_b64 {pair}, s[0:1], s[2:3]",
                f"s_lshr_b64 {pair}, {pair}, 31",
                f"v_mov_b32_e32 v0, s{word}",
                "buffer_store_b32 v0, off, s[8:11], null",
                "s_endpgm",
            ]

        old, new = ops(2, 2), ops(6, 6)
        good = verifier.arithmetic_dataflow(old, new, True)
        bad = verifier.kernel_dataflow(old, ops(6, 7))
        self.check_proofs([good[-1]], [bad[-1]])
        new[1] = "s_lshr_b64 s[6:7], s[2:3], 31"
        with self.assertRaisesRegex(ValueError, "different arithmetic inputs"):
            verifier.arithmetic_dataflow(old, new, True)

    def test_store_address_carry(self):
        def ops(lo, hi):
            return [
                "ds_load_b64 v[0:1], v4",
                "s_wait_dscnt 0x0",
                f"v_readfirstlane_b32 s{lo}, v0",
                f"v_readfirstlane_b32 s{lo + 1}, v1",
                f"s_add_co_u32 s0, s{lo}, s6",
                f"s_add_co_ci_u32 s1, s{hi}, 0",
                "global_store_d16_hi_b16 v4, v2, s[0:1]",
                "s_endpgm",
            ]

        old, new = ops(4, 5), ops(7, 8)
        good = verifier.arithmetic_dataflow(old, new, True)
        bad = verifier.kernel_dataflow(old, ops(7, 5))
        self.check_proofs([good[-1]], [bad[-1]])
        new.insert(5, "s_and_b32 s9, s2, s3")
        with self.assertRaisesRegex(ValueError, "missing low address carry"):
            verifier.kernel_dataflow(old, new)

    def test_indirect_scalar_loads(self):
        def ops(dst, addr):
            return [
                "s_load_b128 s[0:3], s[4:5], 0x0 nv",
                "s_wait_kmcnt 0x0",
                f"s_load_i8 s{dst}, {addr}, 0x2 nv",
                "s_wait_kmcnt 0x0",
                f"s_cvt_f32_i32 s0, s{dst}",
                "v_mov_b32_e32 v1, s0",
                "global_store_b32 v0, v1, s[2:3]",
                "s_endpgm",
            ]

        old, new = ops(4, "s[0:1]"), ops(6, "s[0:1]")
        good = verifier.arithmetic_dataflow(old, new, True)
        bad = verifier.kernel_dataflow(old, ops(6, "s[2:3]"))
        self.check_proofs([good[-1]], [bad[-1]])
        for i in (1, 3):
            with self.assertRaisesRegex(ValueError, "pending scalar load"):
                verifier.kernel_dataflow(old, new[:i] + new[i + 1 :])

    def test_buffer_no_xcnt(self):
        def kernel(dst):
            return f"""; RUN: llc -mtriple=amdgpu12.50-amd-amdhsa -mattr=-wait-xcnt < %s | FileCheck %s
define amdgpu_kernel void @f() {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b128 s[0:3], s[4:5], 0x10 nv
; CHECK-NEXT: s_mov_b32 s{dst}, 0x3ff
; CHECK-NEXT: v_dual_mov_b32 v1, 0 :: v_dual_bitop2_b32 v0, s{dst}, v0 bitop3:0x40
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: buffer_load_u8 v0, v0, s[0:3], null offen nv
; CHECK-NEXT: s_wait_loadcnt 0x0
; CHECK-NEXT: s_endpgm
  ret void
}}"""

        def compare(flag):
            (row,) = verifier.cases(
                *(kernel(dst).replace("-wait-xcnt", flag) for dst in (6, 4))
            )
            return row

        unsafe = compare("+wait-xcnt")[3][-1]
        self.assertEqual(compare("-wait-xcnt,+wait-xcnt")[3][-1], unsafe)
        self.check_proofs([compare("-wait-xcnt")[3][-1]], [unsafe])

    def test_workgroup_fields(self):
        field = "s_bfe_u32 s11, ttmp6, 0x40010"
        mul = "s_mul_i32 s9, s8, s9"
        tail = [
            "s_getreg_b32 s10, hwreg(HW_REG_IB_STS2, 6, 4)",
            "s_cmp_eq_u32 s10, 0",
            "s_cselect_b32 s6, s11, s9",
            "s_endpgm",
        ]
        old, new = [mul, field, *tail], [field, mul, *tail]
        good = verifier.arithmetic_dataflow(old, new, True)
        bad = verifier.kernel_dataflow(old, [field, mul.replace("s8", "s7"), *tail])
        self.check_proofs([good[-1]], [bad[-1]])
        for reg in ("s8", "s9"):
            with self.assertRaisesRegex(ValueError, "different kernel operations"):
                verifier.kernel_dataflow(old, [field.replace("s11", reg), mul, *tail])

    def test_scalar_float_return(self):
        def ops(dst):
            return [
                "s_wait_loadcnt_dscnt 0x0",
                "s_load_b64 s[0:1], s[0:1], 0x0 nv",
                "s_wait_kmcnt 0x0",
                f"s_lshr_b32 {dst}, s0, 16",
                f"s_cvt_f32_f16 {dst}, {dst}",
                f"v_mov_b32_e32 v0, {dst}",
                "s_set_pc_i64 s[30:31]",
            ]

        def compare(dst):
            return verifier.scalar_rename(ops("s0"), ops(dst), shader=True)[-1]

        self.check_proofs([compare("s2")], [compare("s30")])

    def test_odd_width_load_address(self):
        def ops(dst, data):
            return [
                "v_add_nc_u32_e32 v4, 6, v0",
                "v_readfirstlane_b32 s0, v4",
                "s_load_u8 s3, s[0:1], 0x0 nv",
                "s_wait_xcnt 0x0",
                "v_readfirstlane_b32 s0, v0",
                f"s_load_b32 {dst}, s[0:1], 0x0 nv",
                "s_wait_kmcnt 0x0",
                f"v_mov_b32_e32 v0, {data}",
                "global_store_b32 v[2:3], v0, off",
                "s_set_pc_i64 s[30:31]",
            ]

        def compare(dst, data):
            return verifier.scalar_rename(ops("s0", "s0"), ops(dst, data), shader=True)[-1]

        self.check_proofs([compare("s4", "s4")], [compare("s4", "s0"), compare("s30", "s30")])
        changed = ops("s4", "s4")
        changed[0] = "v_add_nc_u32_e32 v4, 4, v0"
        with self.assertRaisesRegex(ValueError, "not a scalar rename"):
            verifier.scalar_rename(ops("s0", "s0"), changed, shader=True)

    bit_load = [
        "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
        "s_mov_b64 s[64:65], 0",
        "v_nop",
        "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
        "s_load_b128 s[0:3], s[4:5], 0x24 nv",
        "s_wait_kmcnt 0x0",
        "s_load_b64 s[2:3], s[2:3], 0x0 nv",
        "s_wait_kmcnt 0x0",
    ]

    def test_expanded_bit_stores(self):
        first = "s_bfe_u32 s4, s3, 0x10014"
        second = "s_bfe_u32 s5, s3, 0x10015"
        tail = [
            "v_dual_mov_b32 v3, 0 :: v_dual_mov_b32 v2, s4",
            "v_dual_mov_b32 v4, s5 :: v_dual_mov_b32 v5, v3",
            "global_store_b128 v3, v[2:5], s[0:1] offset:416",
            "s_endpgm",
        ]

        def expand(ops):
            return verifier.expanded_bit_stores(self.bit_load + ops + tail)

        shape, words, events = expand([first, second])
        self.assertEqual(shape, expand([second, first])[0])
        good = verifier.xcnt_proof((32, words, expand([second, first])[1]), events)
        bad = (32, words, expand([second, first.replace("s3", "s2")])[1])
        self.check_proofs([good], [bad])
        with self.assertRaisesRegex(ValueError, "invalid bit destination"):
            expand([first, second, "s_mov_b32 s1, 0"])
        with self.assertRaisesRegex(ValueError, "undefined bit expansion input"):
            expand([second])

    def test_signed_bit_spills(self):
        def expand(lane, waited=True):
            setup = ["s_wait_xcnt 0x0"] if waited else []
            ops = self.bit_load[:5] + setup + ["s_mov_b32 s5, 0"] + self.bit_load[5:]
            return verifier.expanded_bit_stores(
                ops
                + [
                    "s_lshr_b32 s6, s2, 15",
                    "v_writelane_b32 v1, s6, 0",
                    "v_writelane_b32 v1, s7, 1",
                    "v_writelane_b32 v1, s3, 2",
                    "v_readlane_b32 s9, v1, 1",
                    f"v_readlane_b32 s8, v1, {lane}",
                    "s_bfe_i64 s[8:9], s[8:9], 0x10000",
                    "s_lshr_b32 vcc_lo, s2, 15",
                    "s_bfe_i64 s[6:7], vcc, 0x10000",
                    "v_dual_mov_b32 v0, 0 :: v_dual_mov_b32 v2, s8",
                    "v_dual_mov_b32 v3, s9 :: v_dual_mov_b32 v4, s6",
                    "v_mov_b32_e32 v5, s7",
                    "global_store_b128 v0, v[2:5], s[0:1]",
                    "s_endpgm",
                ]
            )[1:]

        def proof(words, events):
            return verifier.xcnt_proof((32, words[:2], words[2:]), events)

        self.check_proofs(
            [proof(*expand(0))], [proof(*expand(2)), proof(*expand(0, waited=False))]
        )
        with self.assertRaisesRegex(ValueError, "undefined bit expansion input"):
            expand(1)
        with self.assertRaisesRegex(ValueError, "unwritten scratch lane"):
            expand(3)

    def test_tensor_barrier(self):
        prefix = [
            "s_mov_b32 s4, exec_lo",
            "s_mov_b32 exec_lo, 63",
            "s_mov_b32 exec_lo, s4",
            "tensor_load_to_lds s[0:3], s[8:15]",
            "s_barrier_signal -1",
        ]
        save = "s_mov_b32 s6, exec_lo"
        wait = "s_barrier_wait -1"
        adds = "v_dual_add_nc_u32 v2, v5, v2 :: v_dual_add_nc_u32 v3, v4, v3"
        load = "ds_load_b128 v[4:7], v2 offset:32"
        tail = ["s_wait_dscnt 0x0", "s_mov_b32 exec_lo, s6", "s_endpgm"]
        old = prefix + [adds, save, wait, load] + tail
        new = prefix + [save, wait, adds, load] + tail
        good = verifier.arithmetic_dataflow(old, new, True)
        bad = verifier.kernel_dataflow(old, new[:-2] + ["s_mov_b32 exec_lo, s7", "s_endpgm"])
        self.check_proofs([good[-1]], [bad[-1]])
        with self.assertRaisesRegex(ValueError, "different kernel operations"):
            verifier.kernel_dataflow(old, prefix + [save, adds, load, wait] + tail)
        with self.assertRaisesRegex(ValueError, "different arithmetic inputs"):
            early = prefix[:2] + [save] + prefix[2:] + [wait, adds, load] + tail
            verifier.arithmetic_dataflow(old, early, True)

    def test_barrier_call(self):
        old = [
            "s_barrier_wait -1",
            "s_swap_pc_i64 s[30:31], s[2:3]",
            "s_get_pc_i64 s[2:3]",
            "s_add_nc_u64 s[2:3], s[2:3], func2@gotpcrel+4",
            "s_load_b64 s[2:3], s[2:3], 0x0 nv",
            "s_wait_kmcnt 0x0",
            "s_swap_pc_i64 s[30:31], s[2:3]",
            "s_get_barrier_state s0, -1",
            "s_endpgm",
        ]
        new = old[:2] + [x.replace("s[2:3]", "s[12:13]") for x in old[2:]]
        self.check_proofs(
            [verifier.barrier_call(old, new)[-1]],
            [
                verifier.barrier_call(old, new[:4] + old[4:5] + new[5:])[-1],
                verifier.barrier_call(old, new[:6] + old[6:])[-1],
            ],
        )
        with self.assertRaisesRegex(ValueError, "GOT wait"):
            verifier.barrier_call(old, new[:5] + ["s_wait_loadcnt 0x0"] + new[6:])
        with self.assertRaisesRegex(ValueError, "GOT sequence"):
            verifier.barrier_call(old, [x.replace("func2@", "func1@") for x in new])

    def test_async_loop(self):
        old = """; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_kernel void @f() {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_mov_b32 s6, s2
; CHECK-NEXT: s_mov_b32 s7, exec_lo
; CHECK-NEXT: s_mov_b32 exec_lo, 63
; CHECK-NEXT: s_mov_b32 exec_lo, s7
; CHECK-NEXT: .LBB8_1: ; %loop
; CHECK-NEXT: ; =>This Inner Loop Header: Depth=1
; CHECK-NEXT: v_mov_b32_e32 v3, s6
; CHECK-NEXT: global_load_async_to_lds_b32 v3, v1, s[0:1] offset:12
; CHECK-NEXT: ; asyncmark(stages=GLOBAL_LOAD_ASYNC_TO_LDS)
; CHECK-NEXT: s_cmp_lt_u32 s6, s3
; CHECK-NEXT: s_mov_b32 s6, s5
; CHECK-NEXT: s_cbranch_scc1 .LBB8_1
; CHECK-NEXT: ; %bb.2: ; %exit
; CHECK-NEXT: global_store_b32 v1, v3, s[0:1]
; CHECK-NEXT: s_endpgm
  ret void
}"""
        new = old.replace("s6", "s8")

        def compare(text):
            ((_, _, kind, result, error),) = verifier.cases(old, text)
            self.assertEqual(kind, "async_loop")
            return result[-1] if result else error

        left, right = checked_assembly(old), checked_assembly(new)
        mark = "; asyncmark(stages=GLOBAL_LOAD_ASYNC_TO_LDS)"
        for asm in (
            right,
            right.replace(mark, "; asyncmark(stages=TENSOR)"),
            right.replace(mark, "").replace("s_endpgm", mark + "\ns_endpgm"),
        ):
            (row,) = verifier.cases(old, new, lambda line: (left, asm))
            self.assertEqual(row[3] is not None, asm == right)

        self.check_proofs(
            [compare(new)],
            [
                compare(new.replace("s8, s2", "s8, s3")),
                # First iteration still agrees. Only the backedge sees the error.
                compare(new.replace("s8, s5", "s9, s5")),
            ],
        )
        self.assertEqual(compare(new.replace("scc1 .LBB8_1", "scc1 .LBB8_2")), "bad backedge")
        self.assertEqual(
            compare(new.replace("stages=GLOBAL_LOAD_ASYNC_TO_LDS", "stages=TENSOR")),
            "changed async stages",
        )

    def test_kernel_memory_addresses(self):
        def trace(op, wait):
            ops = [op, wait, "s_mov_b32 s7, 0", "s_endpgm"]
            return verifier.kernel_dataflow(ops, ops, kernarg_xcnt=True)[-1]

        store = "global_store_b32 v0, v1, s[6:7]"
        buf = "buffer_store_b32 v0, off, s[4:7], null"
        prefetch = "global_prefetch_b8 v0, s[6:7] scope:SCOPE_SE"
        load = "buffer_load_b32 v0, off, s[4:7], null"
        self.check_proofs(
            [
                trace(store, "s_wait_storecnt 0x0"),
                trace(buf, "s_wait_xcnt 0x0"),
                trace(prefetch, "s_wait_xcnt 0x0"),
                trace(load, "s_wait_loadcnt 0x0"),
                trace(load.replace("null", "s8"), "s_wait_loadcnt_dscnt 0x0"),
            ],
            [
                trace(store, "s_wait_loadcnt 0x0"),
                trace(buf, "s_wait_kmcnt 0x0"),
                trace(prefetch, "s_wait_loadcnt 0x0"),
                trace(prefetch, "s_wait_asynccnt 0x0"),
                trace(load, "s_wait_storecnt 0x0"),
            ],
        )

    def test_async_completion_counters(self):
        def trace(op, wait):
            addr = op.split("s[")[1].split(":")[0]
            ops = [op, wait, f"s_mov_b32 s{addr}, 0", "s_endpgm"]
            return verifier.kernel_dataflow(ops, ops, kernarg_xcnt=True)[-1]

        dma = [
            "global_load_async_to_lds_b32 v2, v1, s[6:7] offset:4",
            "cluster_load_async_to_lds_b32 v2, v1, s[8:9] offset:4",
            "global_store_async_from_lds_b32 v1, v2, s[10:11] offset:4",
        ]
        load = "global_load_b32 v2, v1, s[6:7]"
        self.check_proofs(
            [trace(op, "s_wait_asynccnt 0x0") for op in dma]
            + [trace(load, "s_wait_loadcnt 0x0")],
            [trace(op, "s_wait_loadcnt 0x0") for op in dma]
            + [
                trace(dma[0], "s_wait_asynccnt 0x1"),
                trace(dma[2], "s_wait_storecnt 0x0"),
                trace(load, "s_wait_asynccnt 0x0"),
            ],
        )

    def test_async_backedge_xcnt(self):
        def loop(wait):
            ops = [
                ".LBB2_1:",
                *wait,
                "s_mov_b32 s6, s2",
                "global_load_async_to_lds_b32 v3, v1, s[6:7] offset:12",
                "s_cmp_lt_u32 s2, s3",
                "s_cbranch_scc1 .LBB2_1",
                "s_endpgm",
            ]
            return verifier.async_loop(ops, ops)[-1]

        # Only the second visit can overwrite a pending address.
        self.check_proofs(
            [loop(["s_wait_xcnt 0x0"]), loop(["s_wait_asynccnt 0x0"])],
            [loop([]), loop(["s_wait_xcnt 0x1"]), loop(["s_wait_loadcnt 0x0"])],
        )

    def test_async_backedge_load_result(self):
        ops = [
            ".LBB2_1:",
            "v_mov_b32_e32 v2, 0",
            "global_load_b32 v2, v1, s[6:7]",
            "s_cmp_lt_u32 s2, s3",
            "s_cbranch_scc1 .LBB2_1",
            "s_wait_loadcnt 0x0",
            "s_endpgm",
        ]

        def proof(wait):
            loop = ops[:1] + wait + ops[1:]
            return verifier.async_loop(loop, loop)[-1]

        # The wait on exit cannot protect the next iteration.
        self.check_proofs(
            [proof(["s_wait_loadcnt 0x0"])],
            [proof([]), proof(["s_wait_xcnt 0x0"]), proof(["s_wait_loadcnt 0x1"])],
        )

    def test_async_pipeline(self):
        start = ["s_load_b32 s11, s[4:5], 0x44 nv"]
        add = "s_add_co_u32 s6, s8, 8"
        reads = [
            "s_wait_loadcnt 0x1",
            "v_readfirstlane_b32 s16, v2",
            "s_wait_loadcnt 0x0",
            "v_readfirstlane_b32 s17, v3",
        ]
        tail = [
            "s_add_co_ci_u32 s7, s9, 0",
            ".LBB2_1:",
            "global_load_b32 v2, v1, s[6:7]",
            "s_add_co_u32 s4, s15, 8",
            "s_wait_xcnt 0x0",
            "global_load_async_to_lds_b32 v3, v1, s[6:7] offset:4 nv",
            "global_load_b32 v4, v1, s[0:1]",
            "s_wait_kmcnt 0x0",
            "s_wait_xcnt 0x1",
            "s_add_nc_u64 s[6:7], s[6:7], 4",
            "s_wait_xcnt 0x0",
            "s_cmp_lt_i32 s14, s11",
            "s_wait_loadcnt 0x0",
            "s_cbranch_scc1 .LBB2_1",
            "s_endpgm",
        ]
        old = start + [add] + reads + tail
        new = start + reads + [add] + tail
        clobber = [x.replace("s16, v2", "s8, v2") for x in new]
        self.check_proofs(
            [verifier.async_loop(old, new)[-1]],
            [verifier.async_loop(old, clobber)[-1]],
        )
        # A branch alone cannot drain SMEM. A VMEM issue drains the address
        # read, but the load result still needs KMCNT.
        missing = [x for x in new if x != tail[2]]
        self.check_proofs([], [verifier.async_loop(missing, missing)[-1]])
        with self.assertRaisesRegex(ValueError, "pending scalar load"):
            verifier.async_loop(old, [x for x in new if x != "s_wait_kmcnt 0x0"])
        late = [x.replace("s[6:7], s[6:7]", "s[0:1], s[0:1]") for x in new]
        self.check_proofs([], [verifier.async_loop(late, late)[-1]])

    def test_async_setup(self):
        def body(ops):
            return (
                """; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_kernel void @f() {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b128 s[0:3], s[4:5], 0x24 nv
; CHECK-NEXT: s_wait_xcnt 0x0
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: """
                + "\n; CHECK-NEXT: ".join(ops)
                + """
; CHECK-NEXT: s_mov_b32 exec_lo, 63
; CHECK-NEXT: s_mov_b32 exec_lo, s4
; CHECK-NEXT: global_load_async_to_lds_b32 v2, v1, s[0:1] offset:4
; CHECK-NEXT: ; asyncmark(stages=GLOBAL_LOAD_ASYNC_TO_LDS)
; CHECK-NEXT: s_wait_asynccnt 0x0
; CHECK-NEXT: s_endpgm
  ret void
}"""
            )

        save = "s_mov_b32 s4, exec_lo"
        old = body(["v_mov_b32_e32 v1, 0", "v_mov_b32_e32 v2, s2", save])
        new = body([save, "v_dual_mov_b32 v1, 0 :: v_dual_mov_b32 v2, s2"])

        def compare(text):
            ((_, _, kind, result, error),) = verifier.cases(old, text)
            self.assertEqual(kind, "async_flow")
            return result[-1] if result else error

        self.check_proofs(
            [compare(new)],
            [
                compare(new.replace("v2, s2", "v2, s3")),
                compare(new.replace("exec_lo, s4", "exec_lo, s5")),
            ],
        )
        self.assertEqual(
            compare(new.replace("stages=GLOBAL_LOAD_ASYNC_TO_LDS", "stages=TENSOR")),
            "changed async stages",
        )
        self.assertEqual(
            compare(new.replace("s_wait_asynccnt 0x0", "s_wait_asynccnt 0x1")),
            "different kernel operations",
        )

    def test_mqsad_copies(self):
        old = """; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_b32 s4, s[4:5], 0x34 nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: v_mov_b32_e32 v6, s4
; CHECK-NEXT: v_mov_b32_e32 v7, v8
; CHECK-NEXT: ; def v[2:3], use v[0:1]
; CHECK-NEXT: v_mqsad_u32_u8 v[2:5], v[0:1], v6, v[7:10]
; CHECK-NEXT: ;; force constraint
; CHECK-NEXT: global_store_b128 v6, v[0:3], s[0:1]
; CHECK-NEXT: s_endpgm"""
        new = old.replace("s4,", "s6,").replace(
            "v_mov_b32_e32 v6, s4\n; CHECK-NEXT: v_mov_b32_e32 v7, v8",
            "v_dual_mov_b32 v7, v8 :: v_dual_mov_b32 v6, s6",
        )
        slots = {}

        def compare(text):
            left, src = verifier.mqsad_trace(old, {"CHECK"}, "f", slots)
            right, dst = verifier.mqsad_trace(text, {"CHECK"}, "f", slots)
            self.assertEqual(left, right)
            return "trace", src, dst

        self.check_proofs(
            [compare(new)],
            [
                compare(new.replace("v7, v8", "v7, v9")),
                compare(new.replace("b128 v6", "b128 v7")),
            ],
        )
        with self.assertRaisesRegex(ValueError, "pending MQSAD"):
            compare(new.replace("; CHECK-NEXT: s_wait_kmcnt 0x0", ""))
        with self.assertRaisesRegex(ValueError, "overlapping dual"):
            compare(new.replace("v7, v8", "v6, v8"))

    def test_shader_words(self):
        prefix = ["s_load_b96 s[0:2], s[4:5], 0x0 nv", "s_wait_kmcnt 0x0"]
        old = prefix + ["s_lshr_b32 s12, s2, 24", "s_mov_b32 s11, s12"]
        new = prefix + ["s_lshr_b32 s11, s2, 24"]
        bad = prefix + ["s_lshr_b32 s11, s1, 24"]
        self.check_proofs(
            [verifier.shader_words(old, new, 12)[-1]],
            [verifier.shader_words(old, bad, 12)[-1]],
        )
        with self.assertRaisesRegex(ValueError, "changed shader load prefix"):
            verifier.shader_words(old, new[1:], 12)

    def test_prefetch_address(self):
        def body(dst, use, wait="", high=1):
            return f"""; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define void @f(ptr addrspace(1) inreg %p) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_wait_loadcnt_dscnt 0x0
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: v_mov_b32_e32 v0, 0
; CHECK-NEXT: global_load_b64 v[0:1], v0, s[0:1]
; CHECK-NEXT: s_wait_loadcnt 0x0
{wait}; CHECK-NEXT: v_readfirstlane_b32 s{dst}, v0
; CHECK-NEXT: v_readfirstlane_b32 s{dst + 1}, v{high}
; CHECK-NEXT: s_prefetch_data s[{use}:{use + 1}], 0x0, null, 0
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: s_set_pc_i64 s[30:31]
  %ptr = load ptr addrspace(4), ptr addrspace(1) %p
  call void @llvm.prefetch.p4(ptr addrspace(4) %ptr, i32 0, i32 0, i32 1)
  ret void
}}"""

        before = body(0, 0, "; CHECK-NEXT: s_wait_xcnt 0x0\n")

        def compare(after):
            (row,) = verifier.cases(before, after)
            self.assertEqual(row[2], "prefetch")
            return row[3]

        good = body(2, 2)
        self.check_proofs([], [compare(body(0, 0))[-1]])
        self.assertIsNone(compare(good.replace("s_prefetch_data", "s_prefetch_inst")))
        self.assertIsNone(
            compare(good.replace("; CHECK-NEXT: s_wait_loadcnt 0x0\n", ""))
        )
        self.check_proofs(
            [compare(good)[-1]],
            [compare(body(2, 0))[-1], compare(body(2, 2, high=0))[-1]],
        )

    def test_prefetch_address_reuse(self):
        ops = [
            "s_wait_loadcnt_dscnt 0x0",
            "s_wait_kmcnt 0x0",
            "v_mov_b32_e32 v0, 0",
            "s_mov_b32 s3, 0",
            "global_load_b32 v1, v0, s[0:1]",
            "s_wait_loadcnt 0x0",
            "v_readfirstlane_b32 s2, v1",
            "global_prefetch_b8 v0, s[2:3] scope:SCOPE_SYS",
            "s_set_pc_i64 s[30:31]",
        ]
        trace = verifier.prefetch_trace(ops, shader=False, xcnt=True)[1]
        self.assertEqual(trace[-1], ((2, 3), ()))
        with self.assertRaisesRegex(ValueError, "clobbered vector offset"):
            verifier.prefetch_trace(
                [x.replace("v1", "v0") for x in ops], shader=False, xcnt=True
            )
        ops[3] = "s_mov_b32 s1, 0"
        with self.assertRaisesRegex(ValueError, "pointer load"):
            verifier.prefetch_trace(ops, shader=False, xcnt=True)

        shader = [
            "s_prefetch_data s[0:1], 0x0, null, 0",
            "s_load_b32 s0, s[0:1], 0x0 nv",
            "s_wait_kmcnt 0x0",
            "v_mov_b32_e32 v0, s0",
        ]
        verifier.prefetch_trace(shader, shader=True, xcnt=False)
        prefix = [
            "s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1",
            "s_mov_b64 s[64:65], 0",
            "v_nop",
            "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE",
        ]
        def proof():
            _, steps, events = verifier.prefetch_trace(prefix + shader, shader=True, xcnt=True)
            return verifier.xcnt_proof(("trace", steps, steps), events)

        unsafe = proof()
        shader.insert(1, "s_wait_xcnt 0x0")
        self.check_proofs([proof()], [unsafe])

    def test_indexed_shader_load(self):
        def shader(dst, use, index=2):
            return f"""; RUN: llc -mtriple=amdgpu12.50 < %s | FileCheck %s
define amdgpu_ps float @f(ptr addrspace(4) inreg %p) {{
; CHECK-LABEL: f:
; CHECK: ; %bb.0: ; %entry
; CHECK-NEXT: s_load_b32 s2, s[0:1], 0x0 nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: s_load_b32 s{dst}, s[0:1], s{index} offset:0x40 scale_offset nv
; CHECK-NEXT: s_wait_kmcnt 0x0
; CHECK-NEXT: v_mov_b32_e32 v0, s{use}
; CHECK-NEXT: ; return to shader part epilog
entry:
  %idx = load i32, ptr addrspace(4) %p
  %ptr = getelementptr float, ptr addrspace(4) %p, i32 %idx
  %val = load float, ptr addrspace(4) %ptr
  ret float %val
}}"""

        def compare(after):
            (row,) = verifier.cases(shader(0, 0), after)
            self.assertEqual(row[2], "sgpr_rename")
            return row[3]

        good = shader(2, 2)
        self.assertIsNone(compare(good.replace(" scale_offset", "")))
        self.assertIsNone(compare(good.replace("0x40", "0x44")))
        self.assertIsNone(
            compare(good.replace("CHECK-NEXT: ; return", "CHECK: ; return"))
        )

        def wide(lo, hi):
            return [
                f"s_add_co_u32 s{lo}, s0, s2",
                f"s_add_co_ci_u32 s{lo + 1}, s1, s{hi}",
                f"s_load_b128 s[4:7], s[{lo}:{lo + 1}], 0x0 nv",
                "s_wait_kmcnt 0x0",
                "v_dual_mov_b32 v2, s6 :: v_dual_mov_b32 v3, s7",
            ]

        def address(hi):
            return verifier.scalar_rename(wide(0, 3), wide(2, hi), shader=True)[-1]

        self.check_proofs(
            [compare(good)[-1], address(3)],
            [compare(shader(2, 0))[-1], compare(shader(2, 2, 3))[-1], address(2)],
        )

    def test_sgpr_rename(self):
        def kernel(dst, lo, hi, addr="s[4:5]", store="s[0:1]"):
            ops = [
                f"s_load_b64 {dst}, {addr}, 0x24 nv",
                "s_wait_kmcnt 0x0",
                f"v_permlane16_b32 v0, v0, {lo}, {hi}",
                f"global_store_b32 v1, v0, {store}",
                "s_endpgm",
            ]
            return (
                "; RUN: llc -mtriple=amdgpu13.10 < %s | FileCheck %s\n"
                "define amdgpu_kernel void @f() {\n"
                "; CHECK-LABEL: f:\n; CHECK: ; %bb.0:\n"
                + "".join(f"; CHECK-NEXT: {op}\n" for op in ops)
                + "  ret void\n}"
            )

        before = kernel("s[4:5]", "s4", "s5")
        convergent = before.replace("v_permlane16_", "v_permlanex16_")
        saved = convergent.replace(
            "; CHECK-NEXT:", "; CHECK-NEXT: s_mov_b32 s6, exec_lo\n; CHECK-NEXT:", 1
        )
        (row,) = verifier.cases(saved, convergent)
        self.assertEqual(row[2], "liveness")
        self.assertIsNotNone(row[3])
        (live,) = verifier.cases(saved.replace("s6, exec_lo", "s4, exec_lo"), convergent)
        self.assertIsNone(live[3])

        after = kernel("s[6:7]", "s6", "s7")

        def emitted(left, right):
            (row,) = verifier.cases(before, after, lambda line: (left, right))
            self.assertEqual(row[2], "sgpr_rename")
            return row[3]

        target = "amdgpu13.10-unknown-unknown-unknown-gfx1310"
        left, right = checked_assembly(before, target), checked_assembly(after, target)
        self.assertIsNotNone(emitted(left, right))

        def shifted(line, *, base_line):
            self.assertEqual((line, base_line), (1, 2))
            return left, right

        (row,) = verifier.cases("\n" + before, after, shifted)
        self.assertIsNotNone(row[3])
        self.assertIsNone(emitted(right, right))
        self.assertIsNone(emitted(left, left))
        self.assertIsNone(emitted(left, right.replace("gfx1310", "gfx1250")))
        self.assertIsNone(emitted(left, right.replace("f:", "f: s_delay_alu instid0(VALU_DEP_1)")))

        def compare(new):
            (row,) = verifier.cases(before, new)
            self.assertEqual(row[2], "sgpr_rename")
            return row[3]

        self.check_proofs(
            [compare(after)[-1]],
            [
                compare(kernel("s[6:7]", "s4", "s5"))[-1],
                compare(kernel("s[6:7]", "s7", "s6"))[-1],
                compare(kernel("s[6:7]", "s6", "s7", addr="s[6:7]"))[-1],
                compare(kernel("s[6:7]", "s6", "s7", store="s[6:7]"))[-1],
            ],
        )
        for bad in (
            after.replace("0x24", "0x28"),
            after.replace("s[6:7]", "s[6:8]"),
            after.replace("CHECK-NEXT", "CHECK", 1),
            after.replace("v0, s6", "v1, s6"),
        ):
            self.assertIsNone(compare(bad))

    def test_mir_xcnt_values(self):
        load = "S_LOAD_DWORDX2_IMM {}, 0, 0 :: (dereferenceable invariant load (s64))"
        live = "liveins: $sgpr4_sgpr5"
        src = [
            live,
            "%0:sreg_64 = COPY $sgpr4_sgpr5",
            "%1:sreg_64_xexec = " + load.format("%0"),
            "S_BRANCH %bb.1",
            "bb.1:",
            "%2:sreg_32 = S_MOV_B32 1",
            "S_ENDPGM 0, implicit %1, implicit %2",
        ]
        dst = [
            "successors: %bb.1(0x80000000)",
            live,
            "$sgpr4_sgpr5 = " + load.format("$sgpr4_sgpr5"),
            "S_BRANCH %bb.1",
            "bb.1:",
            live,
            "S_WAIT_XCNT 0",
            "$sgpr6 = S_MOV_B32 1",
            "S_ENDPGM 0, implicit $sgpr4_sgpr5, implicit $sgpr6",
        ]
        store = "BUFFER_STORE_DWORD_VBUFFER_OFFEN {}, {}, {}, {}, 0, 0, 0, implicit $exec :: (store (s32))"
        resource = "$sgpr0_sgpr1_sgpr2_sgpr3"
        before = [
            f"liveins: {resource}, $sgpr8, $vgpr0, $vgpr1",
            f"%0:sgpr_128 = COPY {resource}",
            "%1:sreg_32 = COPY $sgpr8",
            "%2:vgpr_32 = COPY $vgpr0",
            "%3:vgpr_32 = COPY $vgpr1",
            store.format("%2", "%3", "%0", "%1"),
            "%4:sreg_32 = S_MOV_B32 1",
            "S_ENDPGM 0, implicit %4",
        ]
        after = [
            f"liveins: $vgpr1, $vgpr0, $sgpr8, {resource}",
            store.format("$vgpr0", "$vgpr1", resource, "$sgpr8"),
            "S_WAIT_XCNT 0",
            "$sgpr8 = S_MOV_B32 1",
            "S_ENDPGM 0, implicit $sgpr8",
        ]
        values = verifier.mir_xcnt_values
        self.check_proofs([values(src, dst), values(before, after)], [])
        for bad in [
            [dst[0], *dst[2:]],
            [*dst[:5], *dst[6:]],
            [*dst[:5], "liveins: $sgpr4", *dst[6:]],
            [*dst[:5], live + ", $sgpr5", *dst[6:]],
            [*dst[:5], live + ", $sgpr6", *dst[6:]],
            [*dst[:5], "liveins: $sgpr6_sgpr7", *dst[6:]],
            [
                *dst[:2],
                dst[2].replace("IMM $sgpr4_sgpr5", "IMM $sgpr2_sgpr3"),
                *dst[3:],
            ],
            [*dst[:-1], dst[-1].replace("$sgpr6", "$sgpr5")],
            [*dst[:-2], "$sgpr6 = S_MOV_B32 2", dst[-1]],
            [op.replace("$sgpr6", "$sgpr5") for op in dst],
        ]:
            with self.assertRaises(ValueError):
                values(src, bad)
        for old, new in [
            ("$vgpr0", "$vgpr1"),
            ("$vgpr1", "$vgpr0"),
            ("$sgpr8", "$sgpr9"),
        ]:
            with self.assertRaises(ValueError):
                values(before, [after[0], after[1].replace(old, new), *after[2:]])
        with self.assertRaises(ValueError):
            values(before[1:], after)

    def test_mir_xcnt(self):
        load = "$sgpr0 = S_LOAD_DWORD_IMM $sgpr0_sgpr1, 0, 0 :: (dereferenceable invariant load (s32))"
        store = "BUFFER_STORE_DWORD_VBUFFER_OFFEN $vgpr0, $vgpr1, $sgpr4_sgpr5_sgpr6_sgpr7, $sgpr8, 0, 0, 0, implicit $exec :: (store (s32))"
        wait = "S_WAIT_XCNT 0"
        end = "S_ENDPGM 0, implicit $sgpr0"

        def trace(*ops):
            return verifier.mir_xcnt([*ops, end])

        def mov(n):
            return f"renamable $sgpr{n} = S_MOV_B32 1"

        self.check_proofs(
            [
                trace(load, mov(2)),
                trace(load, wait, mov(1)),
                trace(store, wait, mov(7), mov(8)),
            ],
            [
                trace(load, "S_BRANCH %bb.1", mov(1)),
                trace(load, wait, mov(2)),
                trace(store, mov(8)),
            ],
        )
        for ops in ([load, store], [load, "S_WAIT_XCNT 1"], [load, wait]):
            with self.assertRaises(ValueError):
                trace(*ops)

    def test_mir_add64(self):
        run = "# RUN: llc -mtriple=amdgpu10.30 -mattr=+wavefrontsize64 -run-pass=si-fold-operands -o - %s | FileCheck %s"
        header = "---\nname: f\nbody: |\n  bb.0:\n"
        ops = [
            "liveins: $vgpr0_vgpr1",
            "%0:vreg_64 = COPY $vgpr0_vgpr1",
            "%1:sreg_64 = S_MOV_B64 target-flags(amdgpu-abs64) @g",
            "%2:vgpr_32, %3:sreg_64_xexec = V_ADD_CO_U32_e64 %1.sub0, %0.sub0, 0, implicit $exec",
            "%4:vgpr_32, dead %5:sreg_64_xexec = V_ADDC_U32_e64 %1.sub1, %0.sub1, %3, 0, implicit $exec",
            "%6:vreg_64 = REG_SEQUENCE %2, %subreg.sub0, %4, %subreg.sub1",
            "$vgpr0_vgpr1 = COPY %6",
            "SI_RETURN implicit $vgpr0_vgpr1",
        ]

        def extract(old="", new="", feature="+wavefrontsize64"):
            # Change both the checks and llc output, keeping the input unchanged.
            dst = [op.replace(old, new) for op in ops]
            checks = (
                "    ; CHECK-LABEL: name: f\n    ; CHECK: "
                + "\n    ; CHECK-NEXT: ".join(dst)
            )
            source = run + "\n" + header + checks + "\n" + "\n".join(ops) + "\n...\n"
            output = (
                '  target triple = "amdgpu10.30"\n'
                '  define void @f() #0 {\n    ret void\n  }\n'
                f'  attributes #0 = {{ "target-features"="{feature}" }}\n'
                + header
                + "\n".join(dst)
                + "\n...\n"
            )
            encoding, chain = verifier.mir_cases("", source, lambda line: [output])
            self.assertEqual(encoding[3][-1], ("add_co", 10, 64))
            self.assertEqual(chain[2], "mir_add64")
            return chain[3]

        self.check_proofs([extract("%3", "%17")[-1]], [])
        for old, new in [
            ("%3, 0", "%1, 0"),
            ("%1.sub1", "%1.sub0"),
            ("%subreg.sub1", "%subreg.sub0"),
            ("COPY %6", "COPY %0"),
            ("%5:", "%3:"),
            ("@g", "@other"),
            ("liveins: $vgpr0_vgpr1", "liveins: $vgpr0"),
            ("SI_RETURN implicit $vgpr0_vgpr1", "SI_RETURN implicit $vgpr2_vgpr3"),
        ]:
            with self.subTest(old=old):
                self.assertIsNone(extract(old, new))
        with self.assertRaisesRegex(ValueError, "target"):
            extract(feature="+wavefrontsize32")

    def test_mir_cfs(self):
        load = (
            "GLOBAL_LOAD_ASYNC_TO_LDS_B32_SADDR $vgpr0, $sgpr0_sgpr1, $vgpr0, 0, 0, "
            "implicit-def dead $asynccnt, implicit $exec, implicit $asynccnt :: "
            '(volatile "amdgpu-cfs0" load (s32) from %ir.in, addrspace 1), '
            '("amdgpu-cfs0" store (s32) into @lds, addrspace 3)'
        )
        legalized = load.replace(", 0, 0,", ", 0, 152,")
        source = f"""# RUN: llc -mtriple=amdgpu13.10 -verify-machineinstrs -run-pass=si-memory-legalizer %s -o - | FileCheck %s
---
name: f
body: |
  bb.0:
    liveins: $sgpr0_sgpr1, $vgpr0
    ; CHECK-LABEL: name: f
    ; CHECK: liveins: $sgpr0_sgpr1, $vgpr0
    ; CHECK-NEXT: S_WAIT_XCNT_soft 0
    ; CHECK-NEXT: {legalized}
    ; CHECK-NEXT: S_WAIT_SAMPLECNT_soft 0
    ; CHECK-NEXT: S_WAIT_LOADCNT_soft 0
    ; CHECK-NEXT: S_ENDPGM 0
    {load}
    S_ENDPGM 0
...
"""
        output = '--- |\n  target triple = "amdgpu13.10"\n...\n' + source.replace(
            f"    {load}\n",
            f"    S_WAIT_XCNT_soft 0\n    {legalized}\n"
            "    S_WAIT_SAMPLECNT_soft 0\n    S_WAIT_LOADCNT_soft 0\n",
        )
        (row,) = verifier.mir_cases("", source, lambda line: [output])
        self.assertEqual(row[2], "mir_cfs")
        self.assertIsNotNone(row[3], row[4])
        bad = []
        for policy in ("24", "128", "280"):
            (other,) = verifier.mir_cases("", source.replace("152", policy))
            bad.append(other[3][-1])
        self.check_proofs([row[3][-1]], bad)
        for wrong in (
            source.replace("S_WAIT_LOADCNT_soft 0", "S_WAIT_LOADCNT_soft 1"),
            source.replace("0, 152,", "4, 152,"),
            source.replace("amdgpu-cfs0", "amdgpu-cfs1", 1),
        ):
            (row,) = verifier.mir_cases("", wrong)
            self.assertIsNone(row[3])
        (row,) = verifier.mir_cases("", source, lambda line: [output.replace("152", "24")])
        self.assertIsNone(row[3])

    def test_lds_shift(self):
        text = """; RUN: llc -mtriple=amdgpu9.50-amd-amdhsa -global-isel=0 < %s | FileCheck %s
@lds = external addrspace(3) global [0 x i32], align 4
define amdgpu_kernel void @f(i32 %value) {
; CHECK-LABEL: f:
; CHECK: ; %bb.0:
; CHECK-NEXT: s_load_dword s0, s[4:5], 0x0
; CHECK-NEXT: v_and_b32_e32 v0, 0x3ff, v0
; CHECK-NEXT: v_lshlrev_b32_e32 v0, 2, v0
; CHECK-NEXT: s_waitcnt lgkmcnt(0)
; CHECK-NEXT: v_mov_b32_e32 v1, s0
; CHECK-NEXT: ds_write_b32 v0, v1
; CHECK-NEXT: s_endpgm
  %id = call i32 @llvm.amdgcn.workitem.id.x()
  %p = getelementptr [0 x i32], ptr addrspace(3) @lds, i32 0, i32 %id
  store volatile i32 %value, ptr addrspace(3) %p, align 4
  ret void
}
"""
        def check(src, asm=None):
            output = checked_assembly(asm or src, "amdgpu9.50-amd-amdhsa-unknown-gfx950").replace(
                ".amd_amdgpu_isa", ".amdgcn_target"
            )
            (row,) = verifier.cases("", src, lambda line: [output])
            return row[3]

        gisel = text.replace("isel=0", "isel=1 -global-isel-abort=1").replace(
            "; CHECK-NEXT: s_wait", "; CHECK-NEXT: v_add_u32_e32 v0, 0, v0\n; CHECK-NEXT: s_wait"
        )
        self.assertEqual(check(text)[-1], check(gisel)[-1])
        self.assertIsNone(check(text, gisel))
        self.assertIsNone(check(text.replace("i32 %id", "i32 0")))
        self.assertIsNone(check(text.replace("v1, s0", "v1, s1")))
        self.check_proofs([check(text)[-1]], [
            check(text.replace("0x3ff", "0x1ff"))[-1],
            check(text.replace("v0, 2,", "v0, 3,"))[-1],
            check(gisel.replace("v0, 0,", "v0, 1,"))[-1],
        ])

    def test_mir_cselect(self):
        text = """# RUN: llc -mtriple=amdgpu12.50 -run-pass=si-fold-operands -o - %s | FileCheck %s
---
name: f
body: |
  bb.0:
    liveins: $sgpr0, $sgpr1
    ; CHECK-LABEL: name: f
    ; CHECK: liveins: $sgpr0, $sgpr1
    ; CHECK-NEXT: [[X:%[0-9]+]]:sreg_32 = COPY $sgpr0
    ; CHECK-NEXT: [[Y:%[0-9]+]]:sreg_32 = COPY $sgpr1
    ; CHECK-NEXT: S_CMP_EQ_U32 [[X]], [[Y]], implicit-def $scc
    ; CHECK-NEXT: [[Z:%[0-9]+]]:sreg_32 = S_MOV_B32 12345
    ; CHECK-NEXT: S_ENDPGM 0, implicit [[Z]]
    %0:sreg_32 = COPY $sgpr0
    %1:sreg_32 = COPY $sgpr1
    %2:sreg_32 = S_MOV_B32 12345
    %3:sreg_32 = S_MOV_B32 12345
    S_CMP_EQ_U32 %0, %1, implicit-def $scc
    %4:sreg_32 = S_CSELECT_B32 %2, %3, implicit $scc
    S_ENDPGM 0, implicit %4
...
"""
        actual = """  target triple = "amdgpu12.50"
---
name: f
body: |
  bb.0:
    liveins: $sgpr0, $sgpr1
    %0:sreg_32 = COPY $sgpr0
    %1:sreg_32 = COPY $sgpr1
    S_CMP_EQ_U32 %0, %1, implicit-def $scc
    %4:sreg_32 = S_MOV_B32 12345
    S_ENDPGM 0, implicit %4
...
"""
        def check(src, asm):
            row, = verifier.mir_cases("", src, lambda line: [asm])
            return row[3]

        good = check(text, actual)
        different = text.replace("%3:sreg_32 = S_MOV_B32 12345", "%3:sreg_32 = S_MOV_B32 5")
        self.assertIsNone(check(different, actual))
        self.assertIsNone(check(text.replace("%2, %3", "%2, %1"), actual))
        self.assertIsNone(check(text, actual.replace("implicit %4", "implicit %1")))
        self.assertIsNone(check(text, actual.replace("sreg_32 = S_MOV", "sreg_64 = S_MOV")))
        dst = good[1]
        direct = dst[:-2] + ["%2:sreg_64 = S_CSELECT_B64 -1, -1, implicit $scc", dst[-1]]
        move = dst[:-2] + ["%2:sreg_64 = S_MOV_B64 -1", dst[-1]]
        self.check_proofs([good[-1], verifier.mir_cselect(direct, move)], [])
        direct[-2] = direct[-2].replace("-1, -1", "-1, 0")
        self.assertEqual(verifier.mir_cselect(direct, direct), ("mir_cselect", 64))
        with self.assertRaises(ValueError):
            verifier.mir_cselect(direct, move)

    def test_mir_shift_add(self):
        text = """# RUN: llc -mtriple=amdgpu9.50 -run-pass=si-fold-operands -o - %s | FileCheck %s
---
name: f
body: |
  bb.0:
    liveins: $vgpr0
    ; CHECK-LABEL: name: f
    ; CHECK: liveins: $vgpr0
    ; CHECK-NEXT: [[X:%[0-9]+]]:vgpr_32 = COPY $vgpr0
    ; CHECK-NEXT: [[Y:%[0-9]+]]:vgpr_32 = V_LSHLREV_B32_e64 2, [[X]], implicit $exec
    ; CHECK-NEXT: SI_RETURN_TO_EPILOG [[Y]]
    %0:vgpr_32 = COPY $vgpr0
    %1:sreg_32 = S_MOV_B32 0
    %2:vgpr_32 = V_LSHL_ADD_U32_e64 %0, 2, %1, implicit $exec
    SI_RETURN_TO_EPILOG %2
...
"""
        actual = """  target triple = "amdgpu9.50"
---
name: f
body: |
  bb.0:
    liveins: $vgpr0
    %0:vgpr_32 = COPY $vgpr0
    %2:vgpr_32 = V_LSHLREV_B32_e64 2, %0, implicit $exec
    SI_RETURN_TO_EPILOG %2
...
"""
        def check(src, asm):
            row, = verifier.mir_cases("", src, lambda line: [asm])
            return row[3]

        self.check_proofs([check(text, actual)[-1]], [])
        self.assertIsNone(check(text.replace("S_MOV_B32 0", "S_MOV_B32 1"), actual))
        self.assertIsNone(check(text, actual.replace("EPILOG %2", "EPILOG %0")))
        self.assertIsNone(check(text, actual.replace("2, %0", "%0, 2")))
        self.assertIsNone(check(text.replace("2, %1,", "2, 1,"), actual))

    def test_mir_add_co(self):
        mov = "%1:sreg_64 = S_MOV_B64 target-flags(amdgpu-abs64) @g"
        add = "%2:vgpr_32, %3:sreg_64_xexec = V_ADD_CO_U32_e64 %1.sub0, %0.sub0, 0, implicit $exec"
        src = [mov, add]
        narrow = [
            mov,
            "%2:vgpr_32 = V_ADD_CO_U32_e32 %1.sub0, %0.sub0, implicit-def $vcc, implicit $exec",
        ]
        self.check_proofs(
            [verifier.mir_add_co(src, narrow, 9), verifier.mir_add_co(src, src, 10)],
            [verifier.mir_add_co(src, narrow, 10), verifier.mir_add_co(src, src, 14)],
        )
        with self.assertRaises(ValueError):
            verifier.mir_add_co(src, src + narrow, 10)

    def test_mir_allocation_targets(self):
        lo = "llc -mtriple=amdgcn -mcpu=gfx1250 -run-pass=greedy,virt-reg-rewriter -verify-machineinstrs -o - %s | FileCheck %s"
        anti = "llc -mtriple=amdgpu12.50-amd-amdhsa -passes=amdgpu-pre-ra-optimizations,greedy,virt-reg-rewriter,post-RA-hazard-rec,si-insert-waitcnts -amdgpu-anti-hints-rules=none %s -o - | FileCheck %s --check-prefix=NOAH"
        body = "---\nname: f\nbody: |\n  bb.0:\n    S_ENDPGM 0\n...\n"
        for cmd, attr in [
            (lo, '"target-cpu"="gfx1100"'),
            (lo, '"target-cpu"="gfx1250" "target-features"="-xnack"'),
            (lo, ""),
            (anti, '"target-cpu"="gfx1100"'),
            (anti, '"target-features"="-xnack"'),
        ]:
            triple = cmd.split()[1].split("=")[1]
            source = f"# RUN: {cmd}\n" + body
            output = (
                f'  target triple = "{triple}"\n'
                "  define void @f() #0 {\n    ret void\n  }\n"
                f"  attributes #0 = {{ {attr} }}\n"
                + (
                    '  attributes #1 = { "target-cpu"="gfx1250" }\n'
                    if cmd == lo
                    else ""
                )
                + body
            )
            with (
                self.subTest(cmd=cmd, attr=attr),
                self.assertRaisesRegex(ValueError, "target"),
            ):
                list(verifier.mir_cases("", source, lambda line: [output]))

    def test_mir_add_co_output(self):
        run = "# RUN: llc -mtriple=amdgpu10.30 -mattr=+wavefrontsize64 -run-pass=si-fold-operands -o - %s | FileCheck %s"
        ops = [
            "liveins: $vgpr0",
            "%0:sreg_64 = S_MOV_B64 target-flags(amdgpu-abs64) @g",
            "%1:vgpr_32, %2:sreg_64_xexec = V_ADD_CO_U32_e64 %0.sub0, $vgpr0, 0, implicit $exec",
        ]
        header = "---\nname: f\nbody: |\n  bb.0:\n"
        checks = (
            "    ; CHECK-LABEL: name: f\n    ; CHECK: "
            + "\n    ; CHECK-NEXT: ".join(ops)
        )
        body = "".join("    " + op + "\n" for op in ops) + "...\n"
        source = run + "\n" + header + checks + "\n" + body
        output = (
            '  target triple = "amdgpu10.30"\n'
            "  define void @f() #0 {\n    ret void\n  }\n"
            '  attributes #0 = { "target-features"="+wavefrontsize64" }\n'
            + header
            + body
        )

        def extract(text):
            (row,) = verifier.mir_cases("", source, lambda line: [text])
            return row

        self.assertEqual(extract(output)[3][-1], ("add_co", 10, 64))
        self.assertIsNone(extract(output.replace("_e64", "_e32"))[3])
        with self.assertRaisesRegex(ValueError, "target"):
            extract(output.replace("10.30", "11.00"))

    def test_wmma_scales(self):
        asm = """.amd_amdgpu_isa "amdgpu12.50-unknown-unknown-unknown-gfx1250"
f:
 v_mov_b32_e32 v2, 0x125e0
 ds_load_tr8_b64 v[254:255], v2
 s_wait_dscnt 0x0
 v_wmma_scale_f32_16x16x128_f8f6f4 v[0:7], v[8:23], v[24:39], 0, v254, 0
 s_endpgm
.Lfunc_end0:
; ScratchSize: 0
; Occupancy: 1
"""

        def group(start, width):
            return "$" + "_".join(f"vgpr{i}" for i in range(start, start + width))

        log = f"""********** GREEDY REGISTER ALLOCATION **********
can reassign: %43 from $vgpr1 to $vgpr2
********** REWRITE VIRTUAL REGISTERS **********
********** Function: f
> renamable $vgpr2 = V_MOV_B32_e32 2139062143, implicit $exec
> renamable $vgpr0 = lr-split COPY renamable $vgpr2
> early-clobber renamable {group(16, 8)} = V_WMMA_SCALE_F32_16X16X128_F8F6F4_f8_f8_w32_threeaddr {group(24, 16)}, killed {group(24, 16)}, 8, 0, 0, killed $vgpr0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, implicit $exec
> S_ENDPGM 0
"""

        def scales(text, mode):
            return verifier.wmma_scales(text, "f", mode)[1]

        call = (
            "  %v = tail call <8 x float> @llvm.amdgcn.wmma.scale.f32.16x16x128."
            "f8f6f4.v8f32.v16i32.v16i32(i32 0, <16 x i32> %a, i32 0, <16 x i32> %b, "
            "i16 0, <8 x float> zeroinitializer, i32 0, i32 0, i32 %.x, i32 0, i32 0, "
            "i32 0, i1 false, i1 false)"
        )
        other = call.replace("%v =", "%w =").replace("%.x", "0").replace(
            "0, i1 false", "2139062143, i1 false"
        )
        ir = (
            "  %l = tail call <2 x i32> @llvm.amdgcn.ds.load.tr8.b64.v2i32("
            "ptr addrspace(3) getelementptr (i8, ptr addrspace(3) zeroinitializer, i32 75232))\n"
            "  %.x = extractelement <2 x i32> %l, i64 0\n" + call + "\n" + other
        )
        forms = verifier.wmma_scale_forms(ir)
        load, literal = (False, 75232), (True, 0x7F7F7F7F)
        self.assertEqual(forms, ((load, None), (None, literal)))
        address = "getelementptr (i8, ptr addrspace(3) zeroinitializer, i32 75232)"
        zero = verifier.wmma_scale_forms(ir.replace(address, "zeroinitializer"))
        self.assertEqual(zero[0], ((False, 0), None))
        with self.assertRaisesRegex(ValueError, "unknown IR scale"):
            verifier.wmma_scale_forms(ir.replace(address, "%p"))
        with self.assertRaisesRegex(ValueError, "unknown IR scale"):
            verifier.wmma_scale_forms(ir.replace("i64 0", "i64 1"))
        with self.assertRaisesRegex(ValueError, "unsupported WMMA"):
            verifier.wmma_scale_forms(call.replace("%.x", "undef"))
        left, right = scales(asm, None), scales(log, True)
        self.assertEqual(left, (((0, 8), (8, 16), (24, 16), (254, load), None),))
        self.assertEqual(right, (((16, 8), (24, 16), (24, 16), None, (0, literal)),))

        def proof(ops):
            return "wmma_scale", forms, left + right, ops

        self.check_proofs(
            [proof(right + left)],
            [
                proof((((0, 8), (8, 16), (24, 16), (256, load), None),) + right),
                proof(left + (((16, 8), (24, 16), (24, 16), None, (300, literal)),)),
                proof((((0, 8), (8, 16), (24, 16), (254, literal), None),) + right),
                proof(left + (((16, 8), (24, 16), (24, 16), None, None),)),
                proof(left + left),
                proof(scales(asm.replace("0x125e0", "0"), None) + right),
                proof((((0, 8), (8, 16), (24, 16), (255, load), (40, literal)), ((16, 8), (24, 16), (24, 16), None, None))),
                proof((((0, 8), (8, 16), (24, 16), (7, load), None),) + right),
                proof(scales(asm.replace("0:7", "0:6"), None) + right),
                proof(scales(asm.replace("8:23", "8:24"), None) + right),
                proof(left + scales(log.replace(group(16, 8), group(16, 7)), True)),
                proof(scales(asm.replace("8:23", "7:22"), None) + right),
                proof((((0, 8), (8, 16), (497, 16), (254, load), None),) + right),
                proof(left + (((16, 8), (24, 16), (24, 16), None, (16, literal)),)),
            ],
        )
        for text, mode in [
            (asm.replace("v254", "v255"), None),
            (asm.replace("v2, 0x125e0", "v3, 0x125e0"), None),
            (asm.replace("v2, 0x125e0", "v2, v3"), None),
            (asm.replace("v2, 0x125e0", "v2.l, 0x125e0"), None),
            (asm.replace("v[254:255], v2", "v[254:255], v2 offset:4"), None),
            (asm.replace(" v_wmma", " v_mov_b32_e32 v254, 0\n v_wmma"), None),
            (log.replace("2139062143", "2139062142"), True),
            (asm.replace(" v_wmma", " s_endpgm\n v_wmma"), None),
            (log.replace("> early", "> S_ENDPGM 0\n> early"), True),
            (log.replace("> early", "> $exec_lo = S_MOV_B32 0\n> early"), True),
            (log.replace("> early", "> S_BRANCH %bb.2\n> early"), True),
            (log.replace("> early", "> S_SETPC_B64 $sgpr0_sgpr1\n> early"), True),
            (log.replace("> early", "> $sgpr0_sgpr1 = S_SWAPPC_B64 $sgpr2_sgpr3\n> early"), True),
            (log.replace("> early", "> $vgpr1 = IMPLICIT_DEF, implicit-def dead $vgpr0\n> early"), True),
            (log.replace("COPY renamable $vgpr2", "COPY renamable $vgpr3"), True),
            (asm.replace("0:7", "7:0"), None),
            (asm.replace("24:39", "497:512"), None),
            (log.replace("early-clobber ", ""), True),
            (log.replace("_vgpr25_", "_vgpr26_", 1), True),
            (asm.replace("ScratchSize: 0", "ScratchSize: 4"), None),
            (asm.replace("Occupancy: 1", "Occupancy: 2"), None),
            (log, False), (log.replace("can reassign:", ""), True),
            (log.replace("> S_ENDPGM 0", ""), True),
            (log.replace("killed $vgpr0", "%1"), True),
        ]:
            with self.assertRaises(ValueError):
                scales(text, mode)

        loaded = log.replace(
            "V_MOV_B32_e32 2139062143, implicit $exec",
            "V_MOV_B32_e32 75232, implicit $exec\n"
            "> renamable $vgpr2_vgpr3 = DS_LOAD_TR8_B64 killed renamable $vgpr2, 0, 0, implicit $exec",
        )
        self.assertEqual(scales(loaded, True)[0][-1], (0, load))
        with self.assertRaisesRegex(ValueError, "unknown WMMA TR8 address"):
            scales(loaded.replace("$vgpr2, 0, 0", "$vgpr2, 4, 0"), True)

    def test_wmma_masked_flush(self):
        asm = """.amd_amdgpu_isa "amdgpu12.50-unknown-unknown-unknown-gfx1250"
f:
 s_mov_b32 s7, exec_lo
 s_mov_b32 s8, 0
 v_mov_b32_e32 v40, 0x7f7f7f7f
 s_mov_b32 exec_lo, 63
 v_mov_b32_e32 v0, 0
 ds_or_b32 v0, v0
 s_mov_b32 exec_lo, s7
 v_wmma_scale_f32_16x16x128_f8f6f4 v[8:15], v[16:31], v[16:31], 0, v40, 0
 s_endpgm
.Lfunc_end0:
; ScratchSize: 0
; Occupancy: 1
"""
        self.assertEqual(len(verifier.wmma_scales(asm, "f", None)[1]), 1)
        for bad in (
            asm.replace("s8, 0", "s7, 0"),
            asm.replace("exec_lo, s7", "exec_lo, s8"),
            asm.replace("exec_lo, 63", "exec_lo, 31"),
            asm.replace("s_mov_b32 exec_lo, 63", "s_mov_b64 exec, 63"),
            asm.replace("v40", "v0"),
        ):
            with self.assertRaises(ValueError):
                verifier.wmma_scales(bad, "f", None)

    def test_wmma_ds_waits(self):
        asm = """.amd_amdgpu_isa "amdgpu12.50-unknown-unknown-unknown-gfx1250"
f:
 v_mov_b32_e32 v2, 0
 v_dual_mov_b32 v3, 0x125e0 :: v_dual_mov_b32 v4, 1
 ds_load_tr8_b64 v[40:41], v2
 ds_load_tr8_b64 v[42:43], v3
 s_wait_dscnt 0x1
 v_wmma_scale_f32_16x16x128_f8f6f4 v[0:7], v[8:23], v[24:39], 0, v40, 0
 ds_swizzle_b32 v13, v5
 s_wait_dscnt 0x1
 v_dual_mov_b32 v5, v42 :: v_dual_mov_b32 v43, 0
 s_wait_dscnt 0x0
 v_wmma_scale_f32_16x16x128_f8f6f4 v[0:7], v[8:23], v[24:39], 0, v42, 0
 s_endpgm
.Lfunc_end0:
; ScratchSize: 0
; Occupancy: 1
"""
        def proof(text):
            _, ops, trace = verifier.wmma_scales(text, "f", None)
            forms = tuple((op[3][1], None) for op in ops)
            return "ds_wait", ("wmma_scale", forms, ops, ops), (trace,)

        bad = (
            asm.replace("dscnt 0x1", "dscnt 0x2", 1),
            asm.replace("0, v40, 0", "0, v42, 0"),
            asm.replace("ds_swizzle_b32 v13", "ds_swizzle_b32 v43"),
            asm.replace("v13, v5", "v13, v42"),
            asm.replace(" s_wait_dscnt 0x1\n v_dual", " v_dual"),
            asm.replace(" v_wmma", " v_dual_mov_b32 v5, v40 :: v_dual_mov_b32 v43, 0\n v_wmma", 1),
            asm.replace("s_wait_dscnt 0x0", "s_wait_xcnt 0x0"),
        )
        self.check_proofs([proof(asm)], [proof(text) for text in bad])

    def test_mir_lo256(self):
        def group(start):
            return "$" + "_".join(f"vgpr{i}" for i in range(start, start + 32))

        add = "V_ADD_U32_e32 $vgpr32, $vgpr33, implicit $exec"
        uses = "S_NOP 0" + "".join(f", implicit %{i}" for i in range(1, 9))
        src = [f"liveins: {group(0)}, $vgpr32, $vgpr33"]
        src += [f"%0:vreg_1024 = COPY {group(0)}", f"%c:vgpr_32_lo256 = {add}"]
        src += [f"%{i}:vreg_1024 = COPY %0" for i in range(1, 9)]
        src += [uses] * 3 + ["S_ENDPGM 0, implicit %c"]

        def allocation(low, upper):
            wide = [group(i) for i in range(32, 256, 32)]
            dst = [f"liveins: $vgpr32, $vgpr33, {group(0)}"]
            dst += [f"{group(upper)} = COPY {group(0)}", f"$vgpr{low} = {add}"]
            dst += [f"{v} = COPY {group(upper)}" for v in wide]
            use = "S_NOP 0" + "".join(f", implicit {v}" for v in wide + [group(upper)])
            return dst + [use] * 3 + [f"S_ENDPGM 0, implicit $vgpr{low}"]

        good = allocation(0, 256)
        self.check_proofs(
            [verifier.mir_lo256(src, good), verifier.mir_lo256(src, allocation(31, 480))],
            [
                verifier.mir_lo256(src, allocation(*regs))
                for regs in [(288, 256), (32, 256), (0, 240), (0, 481)]
            ],
        )
        for bad in [
            good[1:],
            [good[0].replace("$vgpr33", "$vgpr34"), *good[1:]],
            [*good[:3], good[3].replace(group(256), group(0)), *good[4:]],
            [*good[:2], good[2].replace("$vgpr32", "$vgpr31"), *good[3:]],
            good + ["SI_SPILL_V32_SAVE"],
            good[:-1] + ["S_ENDPGM 0, implicit $vgpr1"],
        ]:
            with self.assertRaises(ValueError):
                verifier.mir_lo256(src, bad)

    def test_ordered_scale_wait(self):
        regs = "$vgpr0_vgpr1_vgpr2_vgpr3_vgpr4_vgpr5_vgpr6_vgpr7"
        scale = f"{regs} = V_WMMA_SCALE_F32_16X16X128_F8F6F4_f8_f8_w32_twoaddr {regs}, 0, implicit $exec"
        mov = "$vgpr30 = V_MOV_B32_e32 $vgpr31, implicit $exec"
        store = "DS_WRITE_B32_gfx9 $vgpr35, $vgpr30, 0, 0, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_2"
        proofs = {}
        for threshold in (1, 2, 3):
            path = [mov, scale, wait.replace("_2", f"_{threshold}"), store]
            with patch.object(verifier, "ordered_paths", return_value=([], [], [path])):
                row = next(verifier.ordered_cases({"kernel": ""}, 1))
            proofs[row[3][-1]] = f"case{threshold}"
            self.assertEqual(row[4], "")
        consume = store.replace("vgpr30", "vgpr0")
        other = "$" + "_".join(f"vgpr{i}" for i in range(8, 16))
        pair = verifier.ordered_wait(
            [scale, scale.replace(regs, other), wait[:-1] + "1", consume]
        )
        proofs["ordered", tuple(pair)] = "case6"
        # A second ordered successor raises both bounds by one. The
        # final store also needs an unconditional wait on the last WMMA.
        wide = scale.replace(
            "V_WMMA_SCALE_F32_16X16X128_F8F6F4_f8_f8",
            "V_WMMA_F32_16X16X64_FP8_FP8",
        ).replace(regs, other)
        last = store.replace("vgpr30", "vgpr8")
        path = [mov, scale, wide, wait[:-1] + "3", store, wait[:-1] + "0", last]
        with patch.object(verifier, "ordered_paths", return_value=([], [], [path])):
            row = next(verifier.ordered_cases({"kernel": ""}, 1))
        proofs[row[3][-1]] = "case4"
        path[-2] = wait
        with patch.object(verifier, "ordered_paths", return_value=([], [], [path])):
            row = next(verifier.ordered_cases({"kernel": ""}, 1))
        proofs[row[3][-1]] = "case5"
        read = "$vgpr0 = DS_READ_B32_gfx9 $vgpr24, 0, 0, implicit $exec"
        proofs["ordered", tuple(verifier.ordered_wait([scale, wait[:-1] + "0", read]))] = "case7"
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(
                verifier,
                "prepare_model",
                return_value=ROOT,
            ),
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "UNKNOWN", "case4": "UNKNOWN", "case6": "PROVED"},
            )

    def test_ordered_scale_replay(self):
        mov = ("mov32", (31,), (30,))
        scale = ("wmmaScale", (), tuple(range(8)))
        proofs = {
            ("ordered", (((mov, scale), 2, threshold, (30,), ()),)): f"case{threshold}"
            for threshold in (1, 2)
        }
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            verifier, "prepare_model", return_value=ROOT
        ):
            out = Path(tmp)
            self.assertEqual(
                verifier.verify(out, proofs), {"case1": "PROVED", "case2": "UNKNOWN"}
            )
            source = out / "Check.lean"
            self.assertIn("xs.all (·.safe false) = false", source.read_text())
            self.assertEqual(
                verifier.check(ROOT, source, out / "replay.log"),
                {"case1": "PROVED", "case2": "PROVED"},
            )

    def test_ordered_pipes(self):
        mov = "$vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec"
        exp = "$vgpr31 = V_EXP_F32_e32 $vgpr95, implicit $mode, implicit $exec"
        sqrt = exp.replace("vgpr31", "vgpr35").replace("V_EXP", "V_SQRT")
        dot = "$vgpr33 = V_DOT4_I32_IU8 8, $vgpr94, 8, $vgpr95, 8, $vgpr33, 0, 0, 0, implicit $exec"
        dp = "$vgpr40_vgpr41 = V_ADD_F64_pseudo_e64 0, $vgpr90_vgpr91, 0, $vgpr92_vgpr93, 0, 0, implicit $mode, implicit $exec"
        store = "DS_WRITE_B32_gfx9 $vgpr31, $vgpr30, 0, 0, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_1"

        def proof(*ops):
            return "ordered", tuple(verifier.ordered_wait(ops))

        self.assertEqual(verifier.valu_event(dp), ("add64", (90, 91, 92, 93), (40, 41)))
        with self.assertRaisesRegex(ValueError, "bad VALU tuple"):
            verifier.valu_event(dp.replace("vgpr41", "vgpr42"))
        regs = "$" + "_".join(f"vgpr{i}" for i in range(48, 56))
        bf16 = f"{regs} = V_SWMMAC_BF16F32_16X16X64_BF16_w32_twoaddr 8, {regs}, 0, implicit $exec"
        self.check_proofs(
            [proof(mov, exp, dp, dot, sqrt, wait, store)],
            [
                proof(mov, bf16, wait, store),
                proof(mov, exp, dp, dot, wait, store),
                proof(mov, exp, dp.replace("_vgpr41", ""), dot, sqrt, wait, store),
            ],
        )

    def test_ordered_targets(self):
        mov = "$vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec"
        cmp = "$sgpr0 = V_CMP_EQ_U64_e64 $vgpr90_vgpr91, $vgpr92_vgpr93, implicit $exec"
        dual = "$vgpr36, $vgpr38 = V_DUAL_ADD_F32_e32_X_ADD_F32_e32_gfx1250 $vgpr92, $vgpr93, $vgpr94, $vgpr95, implicit $mode, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_1"
        store = "DS_WRITE_B32_gfx9 $vgpr96, $vgpr30, 0, 0, implicit $exec"
        header = "---\nname: k\ntracksRegLiveness: false\nbody: |\n  bb.0:\n"
        ops = [
            "S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode",
            "S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
            "S_WAIT_KMCNT 0",
            mov,
            cmp,
            wait,
            store,
            "S_ENDPGM 0",
        ]
        runs, checks, outputs = [], [], {}
        for triple, prefix, threshold in (
            ("12.50s", "GFX1250", 1),
            ("12.51", "GFX1251", 0),
        ):
            run = verifier.ORDERED_RUN.replace("12.50", triple)
            runs.append("# RUN: " + run + " --check-prefixes=CHECK," + prefix)
            ops[5] = wait[:-1] + str(threshold)
            checks.append(
                f"; {prefix}-LABEL: name: k\n; {prefix}: "
                + f"\n; {prefix}-NEXT: ".join(ops)
            )
            outputs[len(runs)] = (
                f'--- |\n  target triple = "amdgpu{triple}"\n...\n'
                + header
                + "\n".join(ops)
                + "\n...\n"
            )
        source = "\n".join(runs) + "\n" + header + "\n".join(checks)
        source += f"\n{mov}\n{cmp}\n{store}\nS_ENDPGM 0\n...\n"
        rows = list(verifier.mir_cases("", source, lambda line: [outputs[line]]))
        self.assertEqual([r[1] for r in rows], [1, 2])
        outputs[2] = outputs[2].replace("VaVdst_0", "VaVdst_1")
        self.assertIsNone(
            list(verifier.mir_cases("", source, lambda line: [outputs[line]]))[1][3]
        )

        def goal(target, op, use=store):
            return "ordered", tuple(verifier.ordered_wait([mov, op, wait, use], target))

        self.check_proofs(
            [r[3][-1] for r in rows] + [goal("generic", dual)],
            [
                goal("gfx1251", cmp),
                goal("generic", cmp),
                goal("generic", dual, store.replace("vgpr30", "vgpr38")),
            ],
        )

    def test_ordered_no_liveins(self):
        body = """name: k
tracksRegLiveness: false
body: |
  bb.0:
    ; CHECK-LABEL: name: k
    ; CHECK: S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode
    ; CHECK-NEXT: S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0
    ; CHECK-NEXT: S_WAIT_KMCNT 0
    ; CHECK-NEXT: $vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec
    ; CHECK-NEXT: S_WAITCNT_DEPCTR .VaVdst_0
    ; CHECK-NEXT: DS_WRITE_B32_gfx9 $vgpr96, $vgpr30, 0, 0, implicit $exec
    ; CHECK-NEXT: S_ENDPGM 0
    $vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec
    DS_WRITE_B32_gfx9 $vgpr96, $vgpr30, 0, 0, implicit $exec
    S_ENDPGM 0"""
        self.assertEqual(
            next(verifier.ordered_cases({"k": body}, 2))[3][-1],
            ("ordered", (((("mov32", (95,), (30,)),), 1, 0, (30, 96), ()),)),
        )
        for bad in (
            body.replace("CHECK-NEXT: DS", "CHECK: DS"),
            body.replace("$vgpr95", "$vgpr94", 1),
            body.replace("CHECK-LABEL: name: k", "CHECK-LABEL: name: x"),
        ):
            self.assertIsNone(next(verifier.ordered_cases({"k": bad}, 2))[3])

    def test_ordered_output(self):
        run = (
            "# RUN: llc -mtriple=amdgpu12.50 -amdgpu-expert-scheduling-mode"
            " -run-pass=si-insert-waitcnts %s -o - | FileCheck %s"
        )
        mov = "$vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec"
        store = "DS_WRITE_B32_gfx9 $vgpr96, $vgpr30, 0, 0, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_0"
        ops = [
            "S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode",
            "S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
            "S_WAIT_KMCNT 0",
            mov,
            wait,
            store,
            "S_ENDPGM 0",
        ]
        header = "---\nname: k\ntracksRegLiveness: false\nbody: |\n  bb.0:\n"
        checks = "; CHECK-LABEL: name: k\n; CHECK: " + "\n; CHECK-NEXT: ".join(ops)
        source = run + "\n" + header + checks + f"\n{mov}\n{store}\nS_ENDPGM 0\n...\n"
        output = '--- |\n  target triple = "amdgpu12.50"\n...\n' + header
        output += "\n".join(ops) + "\n...\n"

        def check(text):
            return next(verifier.mir_cases(source, source, lambda line: [text]))

        self.check_proofs([check(output)[3][-1]], [])
        for bad in (
            output.replace(wait, ""),
            output.replace("VaVdst_0", "VaVdst_1"),
            output.replace(store, "S_NOP 0\n" + store),
        ):
            self.assertIsNone(check(bad)[3])
        for bad in (
            output.replace("12.50", "12.00"),
            output.replace("name: k", "name: other"),
            output + output[output.index(header) :],
        ):
            with self.assertRaises(ValueError):
                check(bad)

    def test_explicit_wait_preserved(self):
        mov = "$vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec"
        exp = "$vgpr31 = V_EXP_F32_e32 $vgpr95, implicit $mode, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_1"
        store = "DS_WRITE_B32_gfx9 $vgpr96, $vgpr97, 0, 0, implicit $exec"
        src = [mov, exp, wait, store, "S_ENDPGM 0"]

        def check(ops):
            body = "\n".join(
                [
                    "name: k",
                    "tracksRegLiveness: false",
                    "body: |",
                    "bb.0:",
                    "; CHECK-LABEL: name: k",
                    "; CHECK: S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode",
                    "; CHECK-NEXT: S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
                    "; CHECK-NEXT: S_WAIT_KMCNT 0",
                    *("; CHECK-NEXT: " + op for op in ops),
                    *src,
                ]
            )
            return next(verifier.ordered_cases({"k": body}, 2))[3]

        independent = check(src)[-1]
        self.assertEqual(independent[0], "explicit_wait")
        self.assertIsNone(check([mov, exp, *src[3:]]))
        self.assertIsNone(check([mov, wait, exp, *src[3:]]))
        self.assertIsNone(check([mov, exp, wait[:-1] + "0", *src[3:]]))

        # An extra wait before a dependent store must not hide a change
        # to the explicit wait before the NOP.
        dependent = store.replace("vgpr97", "vgpr30")
        src = [mov, exp, wait, "S_NOP 0", dependent, "S_ENDPGM 0"]
        emitted = [*src[:4], wait[:-1] + "0", *src[4:]]
        self.check_proofs([independent, check(emitted)[-1]], [check(src)[-1]])
        self.assertIsNone(check([mov, exp, *emitted[3:]]))
        self.assertIsNone(check([mov, exp, "S_NOP 0", wait, *emitted[4:]]))
        self.assertIsNone(check([mov, exp, wait[:-1] + "2", *emitted[3:]]))
        self.assertIsNone(check([mov, exp, wait, "S_NOP 0", mov, *emitted[4:]]))

    def test_ordered_cfg(self):
        mov = "$vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec"
        extra = mov.replace("vgpr30", "vgpr33")
        store = "DS_WRITE_B32_gfx9 $vgpr96, $vgpr30, 0, 0, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_1"
        split = "successors: %bb.1, %bb.2"
        branch = "S_CBRANCH_SCC1 %bb.2, implicit undef $scc"

        def check(ops):
            src = ["bb.0:", *ops, "S_ENDPGM 0"]
            dst = src.copy()
            dst.insert(dst.index(store), wait)
            dst[2:2] = [
                "S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode",
                "S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
                "S_WAIT_KMCNT 0",
            ]
            body = "\n".join(
                [
                    "name: k",
                    "tracksRegLiveness: false",
                    "body: |",
                    "; CHECK-LABEL: name: k",
                    "; CHECK: bb.0:",
                    *("; CHECK-NEXT: " + s for s in dst[1:]),
                    *src,
                ]
            )
            return next(verifier.ordered_cases({"k": body}, 2))[3]

        join = [
            split,
            mov,
            extra,
            branch,
            "bb.1:",
            "successors: %bb.2",
            extra,
            "bb.2:",
            store,
        ]
        join_proof = check(join)[-1]
        self.assertEqual([end for _, end, *_ in join_proof[1]], [2, 3])
        self.assertIsNone(check([*join[:3], branch.replace("bb.2", "bb.1"), *join[4:]]))
        loop = [
            "successors: %bb.1",
            mov,
            "bb.1:",
            split,
            extra,
            store,
            branch.replace("bb.2", "bb.1"),
            "bb.2:",
        ]
        self.check_proofs([join_proof, check(loop)[-1]], [])
        loop[4] = mov
        self.assertIsNone(check(loop))

    def test_ordered_loop_header(self):
        mov = "$vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec"
        exp = "$vgpr31 = V_EXP_F32_e32 $vgpr95, implicit $mode, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_1"
        store = "DS_WRITE_B32_gfx9 $vgpr96, $vgpr97, 0, 0, implicit $exec"
        src = [
            "bb.0:",
            "successors: %bb.1",
            mov,
            exp,
            wait,
            "bb.1:",
            "successors: %bb.1, %bb.2",
            "S_WAITCNT_DEPCTR .VmVsrc_0",
            wait,
            store,
            exp.replace("31", "32"),
            mov.replace("30", "33"),
            "S_CBRANCH_SCC1 %bb.1, implicit undef $scc",
            "bb.2:",
            "S_ENDPGM 0",
        ]
        merged = src[:7] + [wait + "_VmVsrc_0"] + src[9:]
        for bad in (src[:7] + src[9:], src[:7] + [store, wait] + src[10:]):
            with self.assertRaises(ValueError):
                verifier.loop_wait(src, bad)
        dependent = [op.replace("vgpr97", "vgpr33") for op in src]
        self.check_proofs(
            [verifier.loop_wait(src, merged)],
            [
                verifier.loop_wait(src, merged[:7] + [wait] + merged[8:]),
                verifier.loop_wait(src, src[:8] + [wait[:-1] + "2"] + src[9:]),
                verifier.loop_wait(dependent, dependent),
            ],
        )

    def test_ordered_loop_exit_load(self):
        # The final core move orders the entry move, but not the loop's EXP.
        live = "liveins: $vgpr30, $vgpr31, $vgpr95"
        dst = [
            "bb.0:",
            "successors: %bb.1(0x80000000)",
            "liveins: $vgpr31, $vgpr95",
            "S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode",
            "S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
            "S_WAIT_KMCNT 0",
            "$vgpr30 = V_MOV_B32_e32 $vgpr95, implicit $exec",
            "S_BRANCH %bb.1",
            "bb.1:",
            "successors: %bb.3(0x40000000), %bb.2(0x40000000)",
            live,
            "S_CBRANCH_SCC0 %bb.3, implicit undef $scc",
            "bb.2:",
            "successors: %bb.1(0x80000000)",
            live,
            "$vgpr31 = V_EXP_F32_e32 $vgpr95, implicit $mode, implicit $exec",
            "S_BRANCH %bb.1",
            "bb.3:",
            live,
            "$vgpr33 = V_MOV_B32_e32 $vgpr95, implicit $exec",
            "S_WAITCNT_DEPCTR .VaVdst_1",
            "$vgpr64 = GLOBAL_LOAD_DWORD $vgpr30_vgpr31, 0, 0, implicit $exec",
            "S_ENDPGM 0",
        ]
        src = [s for s in dst if not s.startswith(("successors:", "S_SETREG", "S_WAIT"))]
        body = "\n".join(
            [
                "name: k",
                "body: |",
                "; CHECK-LABEL: name: k",
                "; CHECK: bb.0:",
                *("; CHECK-NEXT: " + s for s in dst[1:]),
                *src,
            ]
        )
        with self.assertRaisesRegex(ValueError, "loop interference"):
            verifier.ordered_paths("k", body)
        independent = body.replace("$vgpr31 = ", "$vgpr34 = ")
        row = next(verifier.ordered_cases({"k": independent}, 2))
        self.check_proofs([row[3][-1]], [])

    def test_vmem_wait(self):
        copy = (
            "GLOBAL_LOAD_ASYNC_TO_LDS_B32 $vgpr2, $vgpr0_vgpr1, 0, 0, "
            "implicit-def $asynccnt, implicit $exec, implicit $asynccnt"
            " :: (load (s32), addrspace 1), (store (s32), addrspace 3)"
        )
        store = "GLOBAL_STORE_DWORD $vgpr4_vgpr5, $vgpr2, 0, 0, implicit $exec :: (store (s32), addrspace 1)"
        mov = "$vgpr2 = V_MOV_B32_e32 1, implicit $exec"
        path = [
            copy,
            "S_WAIT_XCNT 0",
            "S_WAITCNT_DEPCTR .VmVsrc_0",
            mov,
            "S_WAITCNT_DEPCTR .VaVdst_0",
            store,
        ]
        pair = verifier.vmem_wait(path)
        self.assertEqual(pair[-2:], ((".xcnt", ".vmVsrc"), (".vaVdst",)))
        with self.assertRaisesRegex(ValueError, "wait"):
            verifier.vmem_wait([copy, "S_WAIT_XCNT 1", *path[2:]])
        with self.assertRaisesRegex(ValueError, "address tuple"):
            verifier.vmem_wait([copy.replace("vgpr1", "vgpr3"), *path[1:]])
        load = "$vgpr2 = BUFFER_LOAD_DWORD_ADDR64 $vgpr0_vgpr1, $sgpr0_sgpr1_sgpr2_sgpr3, 0, 0, 0, 0, implicit $exec"
        proofs = {
            pair: "case1",
            verifier.vmem_wait(
                [load, *path[1:3], mov.replace("vgpr2", "vgpr1")]
            ): "case2",
            verifier.vmem_wait([load, *path[1:4]]): "case3",
            verifier.vmem_wait(
                [*path[:-1], store.replace("vgpr2", "vgpr6")]
            ): "case4",
        }
        for n, i in enumerate((1, 2, 4), 5):
            proofs[verifier.vmem_wait(path[:i] + path[i + 1 :])] = f"case{n}"
        proofs[verifier.vmem_wait([copy, path[2], path[1], *path[3:]])] = "case8"
        with (
            tempfile.TemporaryDirectory() as tmp,
            patch.object(
                verifier,
                "prepare_model",
                return_value=ROOT,
            ),
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "PROVED"},
            )

    def test_ordered_global_loads(self):
        regs = "$" + "_".join(f"vgpr{i}" for i in range(8, 16))
        wmma = f"{regs} = V_WMMA_F32_16X16X64_FP8_FP8_w32_twoaddr {regs}, 8, {regs}, 0, implicit $exec"
        scale = wmma.replace(
            "V_WMMA_F32_16X16X64_FP8_FP8_w32_twoaddr",
            "V_WMMA_SCALE_F32_16X16X128_F8F6F4_f8_f8_w32_threeaddr",
        )
        scale = scale.replace(regs, "$" + "_".join(f"vgpr{i}" for i in range(16, 24)))
        load = "$vgpr64 = GLOBAL_LOAD_DWORD $vgpr8_vgpr9, 0, 0, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_1"
        path = [
            wmma,
            scale,
            wait,
            load,
            "S_WAIT_LOADCNT 0",
            wait[:-1] + "0",
            load.replace("vgpr8_vgpr9", "vgpr16_vgpr17"),
        ]
        windows = verifier.ordered_wait(path)
        self.assertEqual([w[2] for w in windows], [1, 0])
        missing = verifier.ordered_wait(path[:2] + path[3:])
        self.assertEqual(missing[0][1:3], (0, 0))
        self.check_proofs([("ordered", tuple(windows))], [("ordered", tuple(missing))])
        with self.assertRaisesRegex(ValueError, "previous load"):
            verifier.ordered_wait(path[:4] + path[5:])

    def test_ordered_wait(self):
        mov = "$vgpr30 = V_MOV_B32_e32 $vgpr31, implicit $exec"
        trans = "$vgpr32 = V_EXP_F32_e32 $vgpr29, implicit $mode, implicit $exec"
        add = "$vgpr2 = V_ADD_F32_e32 $vgpr0, $vgpr1, implicit $mode, implicit $exec"
        store = "DS_WRITE_B32_gfx9 $vgpr35, $vgpr30, 0, 0, implicit $exec"
        load = "$vgpr0 = DS_READ_B32_gfx9 $vgpr24, 0, 0, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_1"
        with self.assertRaisesRegex(ValueError, "unsupported"):
            verifier.ordered_wait([mov, "V_UNKNOWN", wait, store])
        proofs = {}
        for ops in [
            [mov, trans, add, wait, store],
            [mov, trans, add, wait.replace("_1", "_2"), store],
            [add, mov, wait, load],
            [add, wait, mov, load],
            [mov, wait, add, load],
            [mov, wait.replace("_1", "_15"), store],
            [add, load, wait],
            [mov, store],
            [add, load.replace("vgpr0", "vgpr2")],
            [add, store],
            [add, store, mov, wait.replace("_1", "_0"), store],
        ]:
            pair = "ordered", tuple(verifier.ordered_wait(ops))
            proofs[pair] = f"case{len(proofs)+1}"
        with tempfile.TemporaryDirectory() as tmp, patch.object(
            verifier,
            "prepare_model",
            return_value=ROOT,
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case3": "PROVED", "case10": "PROVED", "case11": "PROVED"},
            )

    def test_mir_wait(self):
        entry = [
            "S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode",
            "S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
            "S_WAIT_KMCNT 0",
        ]
        asm = 'INLINEASM &"v_add_f64 $0, $1, $1", sideeffect attdialect, regdef:VReg_64, def $vgpr2_vgpr3, reguse:VReg_64, $vgpr8_vgpr9'
        store = "GLOBAL_STORE_DWORD $vgpr4_vgpr5, $vgpr3, 0, 0, implicit $exec"
        load = "$vgpr9 = GLOBAL_LOAD_DWORD $vgpr4_vgpr5, 0, 0, implicit $exec"
        valu = "$vgpr6 = V_ADD_F32_e32 $vgpr1, $vgpr1, implicit $mode, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_0"
        end = "S_ENDPGM 0"

        def case(op, waited, expert=True):
            src = [asm, valu, op, end]
            dst = (
                entry[0 if expert else 1 :] + [asm, valu] + [wait] * waited + [op, end]
            )
            return verifier.mir_wait(src, dst, "12.50", expert)

        independent = store.replace("$vgpr3", "$vgpr1")
        self.check_proofs(
            [
                case(store, True),
                case(load, True),
                case(load.replace("$vgpr9", "$vgpr2"), True),
                case(independent, False),
                case(store, False, False),
                case(store.replace("4_vgpr5", "2_vgpr3"), True),
            ],
            [
                case(store, False),
                case(independent, True),
                case(load, False),
                case(store, True, False),
            ],
        )
        src = [asm, valu, store, end]
        for bad in (
            [wait, *src],
            [asm, wait, valu, store, end],
            [asm, valu, wait, independent, end],
            [asm, valu, wait.replace("_0", "_1"), store, end],
        ):
            with self.assertRaises(ValueError):
                verifier.mir_wait(src, entry + bad, "12.50", True)
        src[1] = valu.replace("$vgpr6", "$vgpr3")
        with self.assertRaisesRegex(ValueError, "interfering"):
            verifier.mir_wait(src, entry + src, "12.50", True)

    def test_mir_wait_output(self):
        run = "# RUN: llc -mtriple=amdgpu12.50 -amdgpu-expert-scheduling-mode -run-pass=si-insert-waitcnts %s -o - | FileCheck -check-prefix=GFX1250 %s"
        header = "---\nname: f\nbody: |\n  bb.0:\n    liveins: $vgpr1, $vgpr4_vgpr5\n"
        asm = 'INLINEASM &"v_sin_f32 $0, $1", sideeffect attdialect, regdef:VGPR_32, def $vgpr2, reguse:VGPR_32, $vgpr1'
        store = "GLOBAL_STORE_DWORD $vgpr4_vgpr5, $vgpr2, 0, 0, implicit $exec"
        wait = "S_WAITCNT_DEPCTR .VaVdst_0"
        src = [asm, store, "S_ENDPGM 0"]
        dst = [
            "S_SETREG_IMM32_B32 2, 2074, implicit-def $mode, implicit $mode",
            "S_WAIT_LOADCNT_DSCNT .Loadcnt_0_Dscnt_0",
            "S_WAIT_KMCNT 0",
            asm, wait, store, "S_ENDPGM 0",
        ]
        text = run + "\n" + header + "    ; GFX1250-LABEL: name: f\n"
        text += "    ; GFX1250: liveins: $vgpr1, $vgpr4_vgpr5\n"
        text += "".join(f"    ; GFX1250-NEXT: {op}\n" for op in ["{{  $}}", *dst])
        text += "".join(f"    {op}\n" for op in src) + "...\n"
        output = '  target triple = "amdgpu12.50"\n' + header
        output += "".join(f"    {op}\n" for op in dst) + "...\n"

        def emitted(body):
            (row,) = verifier.mir_cases("", text, lambda _: [body])
            return row[3]

        self.assertIsNotNone(emitted(output))
        self.assertIsNone(emitted(output.replace(wait, "")))
        self.assertIsNone(emitted(output.replace("liveins: $vgpr1", "liveins: $vgpr0")))
        with self.assertRaisesRegex(ValueError, "target"):
            emitted(output.replace("12.50", "12.00"))

    def test_mir_clause(self):
        store = (
            "SCRATCH_STORE_DWORD_ST $vgpr0, 0, 0, implicit $exec, implicit $flat_scr"
        )
        src = [store, "S_NOP 0", store.replace(", 0,", ", 8,", 1)]
        bundle = "BUNDLE implicit $vgpr0, implicit $exec, implicit $flat_scr {"
        dst = [bundle, "S_CLAUSE 2", *src, "}"]
        run = "# RUN: llc -mtriple=amdgpu12.00 -passes=si-insert-hard-clauses"
        check = " %s -o - | FileCheck %s -check-prefix=GFX12"
        text = (
            run
            + check
            + "\n"
            + run
            + " -amdgpu-hard-clause-length-limit=4"
            + check
            + "-4\n"
        )
        text += "---\nname: f\nbody: |\n  bb.0:\n    liveins: $vgpr0\n"
        for key in ("GFX12", "GFX12-4"):
            text += f"    ; {key}-LABEL: name: f\n    ; {key}: liveins: $vgpr0\n"
            text += "".join(f"    ; {key}-NEXT: {op}\n" for op in ["{{  $}}", *dst])
        text += "".join(f"    {op}\n" for op in src) + "...\n"
        rows = list(verifier.mir_cases("", text))
        self.assertEqual([(r[1], r[3][-1][-1]) for r in rows], [(1, 32), (2, 4)])
        self.assertIsNone(
            next(verifier.mir_cases("", text.replace("-NEXT:", ":", 1)))[3]
        )
        output = '  target triple = "amdgpu12.00"\n---\nname: f\nbody: |\n  bb.0:\n    liveins: $vgpr0\n'
        output += "".join(f"    {op}\n" for op in dst) + "...\n"

        def emitted(second):
            return list(verifier.mir_cases("", text, lambda n: [output if n == 1 else second]))

        self.assertEqual(emitted(output), rows)
        changed = emitted(output.replace("S_CLAUSE 2", "S_CLAUSE 1"))
        self.assertEqual(changed[0], rows[0])
        self.assertIsNone(changed[1][3])
        self.assertIsNone(emitted(output.replace("S_NOP 0", ""))[1][3])
        with self.assertRaisesRegex(ValueError, "different MIR functions"):
            emitted(output.replace("name: f", "name: g"))
        for bad in (dst[:-1], dst[1:], [*dst[:2], *src[1:], "}"]):
            with self.assertRaises(ValueError):
                verifier.mir_clause(src, bad, 4)
        self.check_proofs(
            [r[3][-1] for r in rows],
            [
                verifier.mir_clause(src, dst, 2),
                verifier.mir_clause(src, [bundle, "S_CLAUSE 1", *src, "}"], 4),
                verifier.mir_clause(src[::-1], dst, 4),
            ],
        )

    def test_mir_exec(self):
        src = [
            "$vcc = V_CMP_GT_U32_e64 $sgpr0, $vgpr0, implicit $exec",
            "$sgpr6_sgpr7 = S_AND_SAVEEXEC_B64 $vcc, implicit-def $exec, implicit-def $scc, implicit $exec",
        ]
        dst = [
            "V_CMPX_GT_U32_nosdst_e64 $sgpr0, $vgpr0, implicit-def $exec, implicit $exec"
        ]
        live = [
            "S_CBRANCH_EXECZ %bb.2, implicit $exec",
            "S_BRANCH %bb.1",
            "S_ENDPGM 0, implicit $sgpr7",
            "S_ENDPGM 0",
        ]
        keep = ["$sgpr6_sgpr7 = S_MOV_B64 $exec"] + dst
        pair = verifier.mir_exec(src + live, keep + live, "")
        self.assertEqual(pair[0], 64)
        self.assertIn("andSaveexec", pair[1][0])
        self.assertIn("activeMask", pair[2][0])
        # The saved value must be the incoming mask, even on inactive lanes.
        self.check_proofs([pair], [(64, pair[1], (pair[2][0], pair[2][0]))])
        with self.assertRaisesRegex(ValueError, "wave size"):
            verifier.mir_exec(src + live, keep + live, "", wave=32)
        for bad in (
            dst + live,
            keep + live[1:],
            [keep[0], dst[0].replace("$vgpr0", "$vgpr1")] + live,
        ):
            with self.assertRaises(ValueError):
                verifier.mir_exec(src + live, bad, "")
        with self.assertRaises(ValueError):
            verifier.mir_exec(src, dst, "tracksRegLiveness:    false")
        with self.assertRaises(ValueError):
            verifier.mir_exec(src, [dst[0].split(",")[0]], "")

    def test_mir_exec_live_results(self):
        cmp = "$sgpr0 = V_CMP_GT_U32_e64 0, $vgpr0, implicit $exec"
        cmpx = "V_CMPX_GT_U32_nosdst_e64 0, $vgpr0, implicit-def $exec, implicit $exec"
        src = [
            cmp,
            "$sgpr1 = COPY $exec_lo, implicit-def $exec_lo",
            "$sgpr2 = S_AND_B32 $sgpr1, $sgpr0, implicit-def dead $scc",
            "$exec_lo = S_MOV_B32_term $sgpr2",
        ]
        keep = ["$sgpr1 = S_MOV_B32 $exec_lo", cmpx]
        live = ["S_ENDPGM 0, implicit $sgpr1"]
        pair = verifier.mir_exec(src + live, keep + live, "")
        self.assertEqual(pair[0], 32)
        self.assertIn("andB", pair[1][0])
        self.check_proofs([pair], [(32, pair[1], ("v1", "v0"))])
        for reg in ("$sgpr0", "$sgpr2"):
            use = [f"S_ENDPGM 0, implicit {reg}"]
            with self.assertRaisesRegex(ValueError, "live EXEC"):
                verifier.mir_exec(src + use, keep + use, "")
        # Reusing the copy for the AND leaves the masked value in sgpr1.
        reuse = [op.replace("$sgpr2", "$sgpr1") for op in src]
        with self.assertRaisesRegex(ValueError, "live EXEC"):
            verifier.mir_exec(reuse + live, keep + live, "")
        self.assertEqual(
            verifier.mir_exec(reuse, keep, ""), verifier.mir_exec(reuse, [cmpx], "")
        )

    def test_mir_exec_output(self):
        runs = "".join(
            f"# RUN: llc -mtriple=amdgpu{gpu} -run-pass=si-optimize-exec-masking %s -o - | FileCheck %s\n"
            for gpu in ("10.30", "11.00")
        )
        entry = "name: f\nbody: |\n  bb.0:\n    liveins: $vgpr0\n"
        cmpx = "V_CMPX_GT_U32_nosdst_e64 0, $vgpr0, implicit-def $exec, implicit $exec"
        body = f"""---
{entry}    ; CHECK-LABEL: name: f
    ; CHECK: liveins: $vgpr0
    ; CHECK-NEXT: {cmpx}
    ; CHECK-NEXT: S_ENDPGM 0
    $vcc_lo = V_CMP_GT_U32_e64 0, $vgpr0, implicit $exec
    $sgpr6 = S_AND_SAVEEXEC_B32 $vcc_lo, implicit-def $exec, implicit-def $scc, implicit $exec
    S_ENDPGM 0
...
"""
        first = f'  target triple = "amdgpu10.30"\n---\n{entry}    {cmpx}\n    S_ENDPGM 0\n...\n'
        second = first.replace("10.30", "11.00")

        def extract(other):
            (row,) = verifier.mir_cases(
                runs, runs + body, lambda n: [first if n == 1 else other]
            )
            return row[3]

        self.assertIsNotNone(extract(second))
        for bad in (
            second.replace("0, $vgpr0,", "0, $vgpr1,"),
            second.replace(cmpx, "$sgpr6 = S_MOV_B32 $exec_lo\n    " + cmpx),
            second.replace("S_ENDPGM 0", "S_ENDPGM 0, implicit $sgpr6"),
        ):
            self.assertIsNone(extract(bad))
        with self.assertRaisesRegex(ValueError, "target"):
            extract(first)

    def test_vote_comment(self):
        draft = verifier.render_comment(
            ROOT / "docs/PR-comment-template.md", "a" * 40, "b" * 40,
            Counter({("mir_vote", "PROVED"): 3, ("atomic_vote", "PROVED"): 18}), "c" * 40,
        )
        self.assertIn("U32 comparisons or scalar truncation", draft)
        self.assertIn("assuming a shared address", draft)
        self.assertIn("cross-row routing use local models", draft)

    def test_mir_comment(self):
        draft = verifier.render_comment(
            ROOT / "docs/PR-comment-template.md",
            "a" * 40,
            "b" * 40,
            Counter({("mir_exec", "PROVED"): 1}),
            "c" * 40,
        )
        self.assertNotIn("only `.ll`", draft)
        self.assertIn("per MIR function", draft)
        self.assertIn("shared predicate", draft)

    def test_wave_update(self):
        text = """; RUN: opt -S -mtriple=amdgpu12.00-amd-amdhsa -passes=amdgpu-atomic-optimizer %s | FileCheck %s
define amdgpu_kernel void @f(ptr addrspace(1) %ptr, ptr addrspace(1) %out) {
; CHECK-LABEL: define amdgpu_kernel void @f(
; CHECK-SAME: ptr addrspace(1) [[PTR:%.*]], ptr addrspace(1) [[OUT:%.*]]) {
; CHECK-NEXT:    [[TMP1:%.*]] = call i32 @llvm.amdgcn.ballot.i32(i1 true)
; CHECK-NEXT:    [[TMP2:%.*]] = call i32 @llvm.amdgcn.mbcnt.lo(i32 [[TMP1]], i32 0)
; CHECK-NEXT:    [[TMP3:%.*]] = call i32 @llvm.amdgcn.wave.reduce.add.i32(i32 1, i32 1)
; CHECK-NEXT:    [[TMP4:%.*]] = icmp eq i32 [[TMP2]], 0
; CHECK-NEXT:    br i1 [[TMP4]], label %[[BB5:.*]], label %[[BB7:.*]]
; CHECK:       [[BB5]]:
; CHECK-NEXT:    [[TMP6:%.*]] = atomicrmw sub ptr addrspace(1) [[PTR]], i32 [[TMP3]] syncscope("agent") monotonic, align 4
; CHECK-NEXT:    br label %[[BB7]]
; CHECK:       [[BB7]]:
; CHECK-NEXT:    [[TMP8:%.*]] = phi i32 [ poison, [[TMP0:%.*]] ], [ [[TMP6]], %[[BB5]] ]
; CHECK-NEXT:    [[TMP9:%.*]] = call i32 @llvm.amdgcn.readfirstlane.i32(i32 [[TMP8]])
; CHECK-NEXT:    [[TMP10:%.*]] = sub i32 [[TMP9]], [[TMP2]]
; CHECK-NEXT:    store i32 [[TMP10]], ptr addrspace(1) [[OUT]], align 4
; CHECK-NEXT:    ret void
;
  %old = atomicrmw add ptr addrspace(1) %ptr, i32 -1 syncscope("agent") monotonic
  store i32 %old, ptr addrspace(1) %out
  ret void
}
"""
        (case,) = verifier.cases("", text)
        pair = case[3][-1]
        self.assertIn("lanes.take lane", verifier.theorem("case1", pair))
        for old, new in [
            ("i32 -1", "i32 1"),
            ("atomicrmw sub", "atomicrmw add"),
            ("icmp eq", "icmp ne"),
            ("sub i32 [[TMP9]], [[TMP2]]", "sub i32 [[TMP9]], [[TMP3]]"),
            ("store i32 [[TMP10]]", "store i32 [[TMP9]]"),
        ]:
            (bad,) = verifier.cases("", text.replace(old, new))
            self.assertIsNone(bad[3])

    def test_selector_split(self):
        before = fixture("v_mov_b32_e32 v0, v0").replace("amdgcn", "amdgpu9.00")
        after = """; RUN: llc -mtriple=amdgpu9.00 -global-isel=0 < %s | FileCheck --check-prefix=DAG %s
; RUN: llc -mtriple=amdgpu9.00 -global-isel=1 -global-isel-abort=1 -verify-machineinstrs < %s | FileCheck --check-prefix=GI %s
define i32 @f(i32 %x) {
; DAG-LABEL: f:
; DAG-NEXT: v_mov_b32_e32 v0, v0
; GI-LABEL: f:
; GI-NEXT: v_and_b32_e32 v0, -1, v0
  ret i32 %x
}
"""
        (case,) = verifier.cases(before, after)
        self.assertEqual(case[:3], ("f", 2, "added"))
        self.assertIsNotNone(case[3])
        for old, new in [
            ("amdgpu9.00", "amdgpu6.00"),
            ("ret i32 %x", "ret i32 1"),
            ("GI-NEXT", "OTHER-NEXT"),
            ("v_mov_b32_e32 v0, v0", "v_mov_b32_e32 v0, v1"),
        ]:
            with self.assertRaises(ValueError):
                list(verifier.cases(before, after.replace(old, new)))

        target = "amdgpu9.00-amd-amdhsa"
        src, dst = (s.replace("amdgpu9.00", target) for s in (before, after))
        asm = f'.amdgcn_target "{target}-unknown-gfx900"\nf:\n{{}}\n.Lfunc_end0:\n'
        left = asm.format("v_mov_b32_e32 v0, v0")
        right = asm.format("v_and_b32_e32 v0, -1, v0")

        def replay(a, b):
            def output(line, *, base_line):
                self.assertEqual((base_line, line), (1, 2))
                return [a, b]

            return next(verifier.cases(src, dst, output))[3]

        self.assertEqual(replay(left, right), case[3])
        self.assertIsNone(replay(right, left))
        self.assertIsNone(replay(left.replace("gfx900", "gfx906"), right))
        self.assertIsNone(replay(left, right.replace("v0, -1", "v1, -1")))

    def test_mulhi_legalization(self):
        text = """; RUN: llc -mtriple=amdgpu9.00 -global-isel=0 -debug-only=legalizedag -o /dev/null < %s 2>&1 | FileCheck %s
define i32 @f(i32 %x, i32 %y) {
; CHECK: replacing: {{.*}} = llvm.amdgcn.mulhi.i24
; CHECK-NEXT: with: {{.*}} = AMDGPUISD::MULHI_I24
  %p = call i32 @llvm.amdgcn.mulhi.i24(i32 %x, i32 %y)
  ret i32 %p
}
"""
        (case,) = verifier.cases("", text)
        self.assertIn("factor24 true", case[3][-1][1])
        for old, new in [
            ("MULHI_I24", "MULHI_U24"),
            ("CHECK-NEXT", "CHECK"),
            ("ret i32 %p", "ret i32 %x"),
            ("%y)\n", "%x)\n"),
        ]:
            (bad,) = verifier.cases("", text.replace(old, new))
            self.assertIsNone(bad[3])

    def test_minmax_tracking(self):
        raw = """bb.0:
liveins: $vgpr0, $vgpr1, $vgpr2
%x:_(s32) = COPY $vgpr0
%y:_(s32) = COPY $vgpr1
%z:_(s32) = COPY $vgpr2
%a:_(s32) = G_SEXT_INREG %x, 8
%b:_(s32) = G_SEXT_INREG %y, 8
%c:_(s32) = G_SEXT_INREG %z, 16
%m:_(s32) = G_AMDGPU_UMAX3 %a, %b, %c"""
        checks = [
            f"%{reg}:_ KnownBits:{'?' * 32} SignBits:{bits} IsKnownNeverZero:0"
            for reg, bits in zip("xyzabcm", (1, 1, 1, 25, 25, 17, 17))
        ]
        good = verifier.mir_minmax(raw.splitlines(), checks)
        stronger = checks[:-1] + [checks[-1].replace("17", "25")]
        self.check_proofs(
            [good],
            [
                verifier.mir_minmax(raw.splitlines(), stronger),
                verifier.mir_minmax(
                    raw.replace("%b, %c", "%b, %z").splitlines(), checks
                ),
            ],
        )
        for old, new in [("%b, %c", "%b, %q"), ("UMAX3", "UMAX"), ("%c:", "%a:")]:
            with self.assertRaises(ValueError):
                verifier.mir_minmax(raw.replace(old, new).splitlines(), checks)
        with self.assertRaises(ValueError):
            verifier.mir_minmax(raw.splitlines(), checks[::-1])

    def test_mulhi_tracking(self):
        raw = """bb.0:
liveins: $vgpr0, $vgpr1
%x:_(s32) = COPY $vgpr0
%y:_(s32) = COPY $vgpr1
%p:_(s32) = G_INTRINSIC intrinsic(@llvm.amdgcn.mulhi.i24), %x(s32), %y(s32)
$vgpr0 = COPY %p"""
        checks = [
            f"%{reg}:_ KnownBits:{'?' * 32} SignBits:{bits} IsKnownNeverZero:0"
            for reg, bits in zip("xyp", (1, 1, 17))
        ]
        text = """# RUN: llc -mtriple=amdgpu9.00 -passes='print<gisel-value-tracking>' %s -filetype=null 2>&1 | FileCheck %s
---
name: f
body: |
  ; CHECK-LABEL: name: @f
"""
        text += "".join(f"  ; CHECK-NEXT: {s}\n" for s in checks) + raw + "\n...\n"
        report = "name: @f\n" + "".join(f"  {s}\n" for s in checks)
        output = report + '--- |\n  target triple = "amdgpu9.00"\n...\n'
        output += "---\nname: f\nbody: |\n" + raw + "(s32)\n...\n"

        def emitted(body):
            (row,) = verifier.mir_cases("", text, lambda line: [body])
            return row[3]

        self.assertIsNotNone(emitted(output))
        self.assertIsNone(emitted(output.replace("SignBits:17", "SignBits:1")))
        self.assertIsNone(emitted(output.replace("mulhi.i24", "mulhi.u24")))
        self.assertIsNone(emitted(output.replace("  %y:_ KnownBits", "  %x:_ KnownBits")))
        with self.assertRaisesRegex(ValueError, "tracking functions"):
            emitted(report + output)
        pair = verifier.mir_mulhi(raw.splitlines(), checks)
        self.assertIn("signedHigh", verifier.theorem("case1", pair))
        for change in ["17", "IsKnownNeverZero:0", "?"]:
            bad = checks[:2] + [checks[-1].replace(change, "1", 1)]
            with self.assertRaises(ValueError):
                verifier.mir_mulhi(raw.splitlines(), bad)
        with self.assertRaises(ValueError):
            verifier.mir_mulhi(raw.replace("%y(s32)", "%x(s32)").splitlines(), checks)

    def test_mulhi_lds(self):
        ir = """define i32 @f(i32 %x, i32 %y) {
%a = call i32 @llvm.amdgcn.mulhi.u24(i32 %x, i32 %y)
%b = add i32 %a, 64
%p = inttoptr i32 %b to ptr addrspace(3)
%v = load i32, ptr addrspace(3) %p
ret i32 %v
}"""
        ops = """v_mul_hi_u32_u24_e32 v0, v0, v1
s_mov_b32 m0, -1
ds_read_b32 v0, v0 offset:64"""

        def extract(source, output):
            return verifier.mulhi_address(source.splitlines(), output.splitlines())[-1]

        pair = extract(ir, ops)
        self.assertIn("apply ldsBase", verifier.theorem("case1", pair))
        self.check_proofs([pair], [extract(ir, ops.replace("64", "68"))])
        for old, new in [("v0 offset", "v1 offset"), ("64", "65536"), ("-1", "0")]:
            with self.assertRaises(ValueError):
                extract(ir, ops.replace(old, new))
        with self.assertRaises(ValueError):
            extract(ir.replace("addrspace(3)", "addrspace(1)"), ops)

        run = "; RUN: llc -mtriple=amdgpu6.00 -global-isel=0 < %s | FileCheck %s"
        body = [
            "s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)",
            *ops.splitlines(),
            "s_waitcnt lgkmcnt(0)",
            "s_setpc_b64 s[30:31]",
        ]
        checks = "\n".join("; CHECK-NEXT: " + op for op in body)
        source = f"{run}\n; CHECK-LABEL: f:\n{checks}\n{ir}"
        asm = '.amd_amdgpu_isa "amdgpu6.00-unknown-unknown-unknown-gfx600"\nf:\n'
        asm += "\n".join(body) + "\n.Lfunc_end0:\n"

        def replay(text):
            return next(verifier.cases("", source, lambda _: [text]))[3]

        self.assertEqual(replay(asm)[-1], pair)
        for bad in (
            asm.replace("gfx600", "gfx802"),
            asm.replace("offset:64", "offset:68"),
            asm.replace("s_waitcnt lgkmcnt(0)\n", ""),
        ):
            self.assertIsNone(replay(bad))

    def test_mul_store_inputs(self):
        ops = """s_load_dwordx2 s[0:1], s[8:9], 0x0
v_and_b32_e32 v0, 3, v0
v_mul_i32_i24_e32 v0, -5, v0
v_and_b32_e32 v0, 0xffffffe0, v0
v_ashrrev_i32_e32 v1, 31, v0
v_lshlrev_b64 v[0:1], 2, v[0:1]
s_waitcnt lgkmcnt(0)
v_mov_b32_e32 v2, s0
v_mov_b32_e32 v3, s1
v_add_co_u32_e32 v0, vcc, v2, v0
v_addc_co_u32_e32 v1, vcc, v3, v1, vcc
v_mov_b32_e32 v2, 0
global_store_dword v[0:1], v2, off
s_endpgm"""
        inputs = verifier.mul_store_inputs(ops.splitlines())
        self.assertEqual(inputs[:2], ("(s0)", "(s1)"))
        self.assertNotEqual(
            inputs,
            verifier.mul_store_inputs(ops.replace("v3, s1", "v3, s0").splitlines()),
        )
        for old, new in [
            ("v2, off", "v3, off"),
            ("v2, 0", "v2, 1"),
            ("v1, vcc, v3", "v1, vcc, v4"),
        ]:
            with self.assertRaises(ValueError):
                verifier.mul_store_inputs(ops.replace(old, new).splitlines())

    def test_kernel_block_count(self):
        text = """; RUN: opt -mtriple=amdgpu-amd-amdhsa -S -passes=amdgpu-lower-kernel-attributes,instcombine %s | FileCheck %s
define i32 @f() #0 {
; CHECK-LABEL: define i32 @f(
; CHECK-SAME: ) #[[ATTR0:[0-9]+]] {
; CHECK-NEXT: [[ENTRY:.*:]]
; CHECK-NEXT: [[P:%.*]] = call dereferenceable(256) ptr addrspace(4) @llvm.amdgcn.implicitarg.ptr()
; CHECK-NEXT: [[N:%.*]] = load i32, ptr addrspace(4) [[P]], align 4, !invariant.load [[META0]], !noundef [[META0]]
; CHECK-NEXT: ret i32 [[N]]
entry:
  %d = call ptr addrspace(4) @llvm.amdgcn.dispatch.ptr()
  %a = getelementptr i8, ptr addrspace(4) %d, i32 12
  %grid = load i32, ptr addrspace(4) %a, align 4
  %p = call ptr addrspace(4) @llvm.amdgcn.implicitarg.ptr()
  %n = load i32, ptr addrspace(4) %p, align 4
  %g = call i32 @llvm.amdgcn.workgroup.id.x()
  %c = icmp ult i32 %g, %n
  %off = select i1 %c, i64 12, i64 18
  %b = getelementptr i8, ptr addrspace(4) %p, i64 %off
  %s = load i16, ptr addrspace(4) %b, align 2
  %z = zext i16 %s to i32
  %q = udiv i32 %grid, %z
  ret i32 %q
}
attributes #0 = { "uniform-work-group-size" }
"""
        (case,) = verifier.cases("", text)
        self.assertIn("layout :", verifier.theorem("case1", case[3][-1]))
        partial = text.replace(" #0 {", " {").replace(
            "@f(\n; CHECK-SAME: ) #[[ATTR0:[0-9]+]] {", "@f() {"
        )
        for bad in [
            partial,
            text.replace("i32 12", "i32 16"),
            text.replace("%grid, %z", "%n, %z"),
        ]:
            (case,) = verifier.cases("", bad)
            self.assertIsNone(case[3])

    def test_kernel_group_size(self):
        text = """; RUN: opt -mtriple=amdgpu-amd-amdhsa -S -passes=amdgpu-lower-kernel-attributes,instcombine,infer-alignment %s | FileCheck -check-prefix=GCN %s
define amdgpu_kernel void @f(ptr addrspace(1) %out) #0 {
; GCN-LABEL: @f(
; GCN-NEXT: [[P:%.*]] = tail call dereferenceable(256) ptr addrspace(4) @llvm.amdgcn.implicitarg.ptr()
; GCN-NEXT: [[A:%.*]] = getelementptr inbounds nuw i8, ptr addrspace(4) [[P]], i64 12
; GCN-NEXT: [[S:%.*]] = load i16, ptr addrspace(4) [[A]], align 4, !range [[RNG1:![0-9]+]]
; GCN-NEXT: store i16 [[S]], ptr addrspace(1) [[OUT:%.*]], align 2
; GCN-NEXT: ret void
  %g = tail call i32 @llvm.amdgcn.workgroup.id.x()
  %p = tail call ptr addrspace(4) @llvm.amdgcn.implicitarg.ptr()
  %n = load i32, ptr addrspace(4) %p, align 4
  %c = icmp ult i32 %g, %n
  %off = select i1 %c, i64 12, i64 18
  %a = getelementptr inbounds i8, ptr addrspace(4) %p, i64 %off
  %s = load i16, ptr addrspace(4) %a, align 2
  store i16 %s, ptr addrspace(1) %out
  ret void
}
attributes #0 = { "uniform-work-group-size" }
; GCN: [[RNG1]] = !{i16 1, i16 1025}
"""
        (case,) = verifier.cases("", text)
        self.assertIn("active :", verifier.theorem("case1", case[3][-1]))
        self.assertEqual(list(verifier.cases(text, text.replace("RNG1", "RNG3"))), [])
        for old, new in [
            ("uniform-work-group-size", "other"),
            (" #0 {", " {"),
            ("i64 18", "i64 20"),
            ("[[P]], i64 12", "[[P]], i64 14"),
            ("[[A]], align", "[[P]], align"),
            ("icmp ult", "icmp ule"),
            ("1025", "1024"),
        ]:
            (bad,) = verifier.cases("", text.replace(old, new))
            self.assertIsNone(bad[3])

    def test_dispatch_index_field(self):
        def pair(mask):
            kind, result = verifier.compare_slices(
                ["s_bfe_u32 s0, ttmp8, 0x190000"], [f"s_and_b32 s0, ttmp8, {mask}"]
            )
            self.assertEqual(kind, "field")
            self.assertEqual(result[2], "s0 and SCC")
            return result[-1]

        good = pair("0x1ffffff")
        self.assertEqual(good[1][1], "(bfeU ttmp8 0x190000).2")
        self.assertEqual(good[2][1], "(andB ttmp8 0x1ffffff).2")
        self.check_proofs([good], [pair("0xffffff")])

    def test_wrong_immediate(self):
        before = fixture("s_bfe_u32 s0, s0, 0x10000")
        proofs = {}
        for value in (1, 3):
            (case,) = verifier.cases(before, fixture(f"s_and_b32 s0, s0, {value}"))
            proofs[case[3][-1]] = f"case{value}"
        (swap,) = verifier.cases(
            fixture("v_and_b32_e32 v0, v0, v1"), fixture("v_and_b32_e32 v0, v1, v0")
        )
        proofs[swap[3][-1]] = "case2"
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(
            StringIO()
        ), patch.object(
            verifier,
            "prepare_model",
            return_value=ROOT,
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "PROVED"},
            )


if __name__ == "__main__":
    unittest.main()
