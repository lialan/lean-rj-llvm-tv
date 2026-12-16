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
        self.assertTrue(
            draft.rstrip().endswith("added NATIVE 1\nchanged PROVED 2\n```")
        )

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
        verifier.ballot(ir, ops)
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
        proofs = {r[-1]: f"case{i}" for i, r in enumerate(good + bad)}
        self.assertEqual(len(proofs), len(good + bad))
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(
            StringIO()
        ), patch.object(
            verifier,
            "prepare_model",
            return_value=ROOT / ".lake/packages/lean-rj-arith",
        ):
            self.assertEqual(
                verifier.verify(Path(tmp), proofs),
                {f"case{i}": "PROVED" for i in range(len(good))},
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
                    ROOT / ".lake/packages/lean-rj-arith", path, Path(tmp) / "log"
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
        verifier.mir_exec(src + live, keep + live, "")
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
