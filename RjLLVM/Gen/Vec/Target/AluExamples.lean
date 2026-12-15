-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Alu

/-!
# The vector class, target side: the VALU checkers on the PR 252830 kernels

The checkers of `RjLLVM.Gen.Vec.Target.Alu` (`pkmaxB`, `cvtu16B`, `cvtbyteB`), evaluated by the
kernel (`decide +kernel`) on the code of the `t_max_i16_v_test_imax_sge_v3i16` and
`t_cvt_f32_ubyte_load_v7i8_to_v7f32` kernels (base and head, `O3-sdag`), and the step facts they
give. The word index `k` is the instruction's first word in the code array. Each evaluation
takes about 2 s, nearly all of it the decode of the instruction.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target.AluExamples

open RjIsa RjIsa.Logic.Cdna5.Auto RjLLVM.Gen.Vec.Target

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

/-- `t_max_i16_v_test_imax_sge_v3i16`, base side (`O3-sdag/kernel.s`, `scripts/asm_words.py`). -/
def maxBase : Array (BitVec 32) := #[
  0xB9800641, 0x00000001, 0xBEC00180, 0x7E000000, 0xEE174040, 0x00040000,
  0x00000000, 0xBF850001, 0xF4104100, 0xF8000000, 0xF4102080, 0xF8000010,
  0x30000083, 0xBFC70000, 0xBF850003, 0xEE048006, 0x00000001, 0x00000400,
  0xEE048002, 0x00000002, 0x00000400, 0xEE050006, 0x00000003, 0x00000000,
  0xEE050002, 0x00000004, 0x00000000, 0xBFC00003, 0x7E02D701, 0xBFC00002,
  0x7E04D702, 0xBFC00000, 0xCC074003, 0x1A020903, 0xBF870002, 0xCC074001,
  0x1A020501, 0xBF850001, 0xEE068004, 0x01800000, 0x00000000, 0xEE064004,
  0x00800000, 0x00000400, 0xBFB00000]

/-- `t_max_i16_v_test_imax_sge_v3i16`, head side (`O3-sdag/kernel.s`, `scripts/asm_words.py`). -/
def maxHead : Array (BitVec 32) := #[
  0xB9800641, 0x00000001, 0xBEC00180, 0x7E000000, 0xEE174040, 0x00040000,
  0x00000000, 0xBF850001, 0xF4104100, 0xF8000000, 0xF4102080, 0xF8000010,
  0x30000083, 0xBFC70000, 0xBF850003, 0xEE048006, 0x00000001, 0x00000400,
  0xEE048002, 0x00000002, 0x00000400, 0xEE050002, 0x00000003, 0x00000000,
  0xEE050006, 0x00000004, 0x00000000, 0xBFC00002, 0xCC074001, 0x1A020501,
  0xBFC00000, 0xCC074002, 0x1A020704, 0xBF850001, 0xEE064004, 0x00800000,
  0x00000400, 0xEE068004, 0x01000000, 0x00000000, 0xBFB00000]

/-- `t_cvt_f32_ubyte_load_v7i8_to_v7f32`, base side (`O3-sdag/kernel.s`, `scripts/asm_words.py`). -/
def ubyteBase : Array (BitVec 32) := #[
  0xB9800641, 0x00000001, 0xBEC00180, 0x7E000000, 0xEE174040, 0x00040000,
  0x00000000, 0xF4104000, 0xF8000000, 0xCA220080, 0x08060083, 0xBFC70000,
  0xBF850002, 0xEE048002, 0x00000000, 0x00000407, 0xEE040002, 0x00000001,
  0x00000607, 0xEE050002, 0x00000004, 0x00000007, 0xBFC00002, 0x7E12D700,
  0xBFC00001, 0x7E0C2301, 0xBFC00000, 0x7E062904, 0x7E042704, 0x7E022504,
  0x7E002304, 0x7E0A2509, 0x7E082309, 0xBF850001, 0xEE074000, 0x00000000,
  0x00000008, 0xEE070000, 0x02000000, 0x00001008, 0xBFB00000]

/-- `t_cvt_f32_ubyte_load_v7i8_to_v7f32`, head side (`O3-sdag/kernel.s`, `scripts/asm_words.py`). -/
def ubyteHead : Array (BitVec 32) := #[
  0xB9800641, 0x00000001, 0xBEC00180, 0x7E000000, 0xEE174040, 0x00040000,
  0x00000000, 0xF4104000, 0xF8000000, 0xCF448083, 0x00000080, 0x09000007,
  0xBFC70000, 0xBF850002, 0xEE040002, 0x00000000, 0x00000607, 0xEE050002,
  0x00000008, 0x00000007, 0xEE048002, 0x00000004, 0x00000407, 0xBFC00002,
  0x7E0C2300, 0xBFC00001, 0x7E062908, 0xBFC00000, 0x7E0A2504, 0x7E082304,
  0x7E042708, 0x7E022508, 0x7E002308, 0xBF850001, 0xEE070000, 0x02000000,
  0x00001009, 0xEE074000, 0x00000000, 0x00000009, 0xBFB00000]

/-! ## `v_pk_max_i16` -/

-- base: `v_pk_max_i16 v3, v3, v4` and `v_pk_max_i16 v1, v1, v2`
example : pkmaxB maxBase 32 2 3 (.vgpr 3) (.vgpr 4) = true := by decide +kernel
example : pkmaxB maxBase 35 2 1 (.vgpr 1) (.vgpr 2) = true := by decide +kernel
-- head: `v_pk_max_i16 v1, v1, v2` and `v_pk_max_i16 v2, v4, v3`
example : pkmaxB maxHead 28 2 1 (.vgpr 1) (.vgpr 2) = true := by decide +kernel
example : pkmaxB maxHead 31 2 2 (.vgpr 4) (.vgpr 3) = true := by decide +kernel
-- wrong operands, wrong class
example : pkmaxB maxHead 31 2 2 (.vgpr 3) (.vgpr 4) = false := by decide +kernel
example : pkmaxB maxBase 28 2 1 (.vgpr 1) (.vgpr 2) = false := by decide +kernel

example (b : BitVec 64) : InstOk b maxHead 31 2 (wBinary 2 pkMaxLane (.vgpr 4) (.vgpr 3)) :=
  pkmaxB_sound (code := maxHead) (k := 31) (n := 2) (D := 2) (a := .vgpr 4) (c := .vgpr 3)
    (by decide +kernel) b

/-! ## `v_cvt_u32_u16_e32 vD, vS.l` -/

-- `v_cvt_u32_u16_e32 v1, v1.l`, `v_cvt_u32_u16_e32 v2, v2.l`, `v_cvt_u32_u16_e32 v9, v0.l`
example : cvtu16B maxBase 28 1 1 (.vgpr 1) = true := by decide +kernel
example : cvtu16B maxBase 30 1 2 (.vgpr 2) = true := by decide +kernel
example : cvtu16B ubyteBase 23 1 9 (.vgpr 0) = true := by decide +kernel
example : cvtu16B maxBase 28 1 2 (.vgpr 1) = false := by decide +kernel

example (b : BitVec 64) : InstOk b maxBase 28 1 (wUnary 1 cvtU16Lane (.vgpr 1)) :=
  cvtu16B_sound (code := maxBase) (k := 28) (n := 1) (D := 1) (a := .vgpr 1)
    (by decide +kernel) b

/-! ## `v_cvt_f32_ubyteN_e32` -/

-- base
example : cvtbyteB ubyteBase 25 0 1 6 (.vgpr 1) = true := by decide +kernel
example : cvtbyteB ubyteBase 27 3 1 3 (.vgpr 4) = true := by decide +kernel
example : cvtbyteB ubyteBase 28 2 1 2 (.vgpr 4) = true := by decide +kernel
example : cvtbyteB ubyteBase 29 1 1 1 (.vgpr 4) = true := by decide +kernel
example : cvtbyteB ubyteBase 30 0 1 0 (.vgpr 4) = true := by decide +kernel
example : cvtbyteB ubyteBase 31 1 1 5 (.vgpr 9) = true := by decide +kernel
example : cvtbyteB ubyteBase 32 0 1 4 (.vgpr 9) = true := by decide +kernel
-- head
example : cvtbyteB ubyteHead 24 0 1 6 (.vgpr 0) = true := by decide +kernel
example : cvtbyteB ubyteHead 26 3 1 3 (.vgpr 8) = true := by decide +kernel
example : cvtbyteB ubyteHead 28 1 1 5 (.vgpr 4) = true := by decide +kernel
example : cvtbyteB ubyteHead 29 0 1 4 (.vgpr 4) = true := by decide +kernel
example : cvtbyteB ubyteHead 30 2 1 2 (.vgpr 8) = true := by decide +kernel
example : cvtbyteB ubyteHead 31 1 1 1 (.vgpr 8) = true := by decide +kernel
example : cvtbyteB ubyteHead 32 0 1 0 (.vgpr 8) = true := by decide +kernel
-- wrong byte index, `N` out of range
example : cvtbyteB ubyteHead 26 2 1 3 (.vgpr 8) = false := by decide +kernel
example : cvtbyteB ubyteHead 26 7 1 3 (.vgpr 8) = false := by decide +kernel

example (b : BitVec 64) :
    InstOkM b ubyteHead 26 1 (wUnary 3 (f32Byte 3) (.vgpr 8)) bodyMode :=
  cvtbyteB_sound (code := ubyteHead) (k := 26) (N := 3) (n := 1) (D := 3) (a := .vgpr 8)
    (by decide +kernel) b

end RjLLVM.Gen.Vec.Target.AluExamples
