-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Ring
import RjLLVM.Gen.Target.Prog

/-!
# `v_bitop3_b32` and the bitwise normal form

The joins of the `bitop3_*` fixtures (`rnormE` of the source's and of the machine's
expression, `RjLLVM.Gen.Ring`), checked by the kernel, and joins that must fail: a wrong truth
table, swapped operands.
-/

namespace RjLLVMTest.Bitop3

open RjLLVM.Gen RjLLVM.Gen.LExpr RjLLVM.Gen.Target.VTern

/-- `(x & s) | (y & ~s)`, the IR of `bitop3_mux_i32`. -/
def mux : LExpr :=
  .ac .or (.ac .and (.buf 1) (.arg 3)) (.ac .and (.buf 2) (.ac .xor (.arg 3) (.const 4294967295)))

/-- The SelectionDAG form: `v_bitop3_b32 v1, x, y, s bitop3:0xe4`. -/
example : rnormE mux = rnormE (bitop3E 0xe4#8 (.buf 1) (.buf 2) (.arg 3)) := by decide +kernel

/-- The GlobalISel form: `v_bitop3_b32 v1, y, x, s bitop3:0xd8`. -/
example : rnormE mux = rnormE (bitop3E 0xd8#8 (.buf 2) (.buf 1) (.arg 3)) := by decide +kernel

/-- A wrong table is not identified. -/
example : LExpr.beq (rnormE mux) (rnormE (bitop3E 0xe5#8 (.buf 1) (.buf 2) (.arg 3))) = false := by
  decide +kernel

/-- Swapped operands are not identified. -/
example : LExpr.beq (rnormE mux) (rnormE (bitop3E 0xe4#8 (.buf 2) (.buf 1) (.arg 3))) = false := by
  decide +kernel

/-- `(x | y) & s`: `bitop3:0xc8` on `(y, s, x)`. -/
example : rnormE (.ac .and (.ac .or (.buf 2) (.buf 1)) (.arg 3)) =
    rnormE (bitop3E 0xc8#8 (.buf 2) (.arg 3) (.buf 1)) := by decide +kernel

/-- `(x | y) ^ 255`: a literal operand (`bitop3:0x36`). -/
example : rnormE (.ac .xor (.ac .or (.buf 2) (.buf 1)) (.const 255)) =
    rnormE (bitop3E 0x36#8 (.buf 2) (.const 255) (.buf 1)) := by decide +kernel

/-- `~x & y`: a repeated operand (`bitop3:0x30` on `(y, x, y)`). -/
example : rnormE (.ac .and (.buf 2) (.ac .xor (.buf 1) (.const 4294967295))) =
    rnormE (bitop3E 0x30#8 (.buf 2) (.buf 1) (.buf 2)) := by decide +kernel

/-- A constant bit by bit: `((x ^ 1234) & x) | y` and `v_and_or_b32 x, 0xfffffb2d, y`. -/
example : rnormE (.ac .or (.ac .and (.ac .xor (.buf 1) (.const 1234)) (.buf 1)) (.buf 2)) =
    rnormE (.ac .or (.ac .and (.buf 1) (.const 0xfffffb2d)) (.buf 2)) := by decide +kernel

/-- A region on which a leaf has no effect: `(x & y) | (x & ~y)` is `x`, in ring form (`x + 1`
is a polynomial of `x`). -/
example : rnormE (.ac .add (.ac .or (.ac .and (.buf 1) (.buf 2))
      (.ac .and (.buf 1) (.not (.buf 2)))) (.const 1)) =
    rnormE (.ac .add (.buf 1) (.const 1)) := by decide +kernel

/-- `xor3` in two association orders. -/
example : rnormE (.ac .xor (.ac .xor (.buf 2) (.buf 1)) (.arg 3)) =
    rnormE (.ac .xor (.buf 1) (.ac .xor (.arg 3) (.buf 2))) := by decide +kernel

end RjLLVMTest.Bitop3
