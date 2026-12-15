# SPDX-License-Identifier: MIT
"""Local controls for the FileCheck slice extractor and Lean proof gate."""

import sys
import tempfile
import unittest
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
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


class SliceTests(unittest.TestCase):
    def test_changed_configuration(self):
        before = fixture("v_mov_b32_e32 v0, v0")
        with self.assertRaisesRegex(ValueError, "RUN"):
            list(verifier.cases(before, before.replace("llc ", "llc -O0 ")))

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
        self.assertIn("elan toolchain install leanprover/lean4:v4.36.0", draft)
        self.assertIn("`lake` is on your `PATH`", draft)
        self.assertIn("only `.ll` files", draft)
        intro = draft.split("**Here are the results**")[0]
        self.assertIn("`.mir` files are outside the proof", intro)
        self.assertIn("old and new", intro)
        self.assertIn("IR operation", intro)
        self.assertNotIn("**Scope**", draft)
        self.assertNotIn("<details>", draft)
        self.assertIn("exit status 1", draft)
        self.assertTrue(draft.rstrip().endswith("added NATIVE 1\nchanged PROVED 2\n```"))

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
            return_value=ROOT / ".lake/packages/lean-rj-arith",
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "PROVED"},
            )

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
            return_value=ROOT / ".lake/packages/lean-rj-arith",
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {"case1": "PROVED", "case2": "PROVED"},
            )


if __name__ == "__main__":
    unittest.main()
