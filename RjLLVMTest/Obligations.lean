-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.SeqExamples

/-!
# Definedness obligations and failed joins (negative tests)

* `add nsw` (`fixtures/add_nsw_i32`): the machine's `v_add_nc_u32` wraps; the IR's result is
  poison on a signed overflow. The plain analysis (`srcAnalyze`, the TV3 path) rejects the kernel;
  the extended analysis accepts it only with the obligation `add nsw` defined, and the
  obligation is false on an overflowing input, so `ew_seq_tv` says nothing about that input.
* `llvm.abs.i32 (x, i1 true)` (`fixtures/abs_i32`): the obligation `x ≠ INT_MIN`.
* A wrong opcode (`ashr` for `lshr`) or a wrong operation (signed for unsigned minimum) has a
  different normal form: no join, so no theorem.
-/

namespace RjLLVMTest.Obligations

open RjLLVM.Gen RjLLVM.Gen.Source RjLLVM.Gen.SeqExamples

/-- The TV3 path does not accept `add nsw`: its source analysis has no obligations. -/
example : srcAnalyze AddNswI32.defn AddNswI32.dl = none := by decide +kernel

/-- The obligation is the IR's `add nsw` of the two loaded words. -/
example : AddNswI32.obls = [.bin (.add false true) (.buf 2) (.buf 1)] := rfl

/-- Two inputs in every lane: `0x7FFFFFFF + 1` overflows (signed), `1 + 2` does not. -/
def ovf : Nat → Fin 32 → BitVec 32 := fun k _ => if k = 2 then 0x7FFFFFFF#32 else 1#32
def small : Nat → Fin 32 → BitVec 32 := fun k _ => if k = 2 then 1#32 else 2#32

example : (Obl.bin (.add false true) (.buf 2) (.buf 1)).holds (laneEnv ovf (fun _ => 0) 0) =
    false := by decide +kernel

example : (Obl.bin (.add false true) (.buf 2) (.buf 1)).holds (laneEnv small (fun _ => 0) 0) =
    true := by decide +kernel

/-- On the overflowing input the obligations do not hold: the theorem has no claim there. -/
example : ¬ OblsHold AddNswI32.obls ovf (fun _ => 0) := fun h => by
  have := h 0 _ List.mem_cons_self
  revert this
  decide +kernel

/-- `llvm.abs` with `is_int_min_poison`: the obligation fails at the minimum only. -/
example : AbsI32.obls = [.notMin (.buf 1)] := rfl

example : (Obl.notMin (.buf 1)).holds (laneEnv (fun _ _ => 0x80000000#32) (fun _ => 0) 0) =
    false := by decide +kernel

example : (Obl.notMin (.buf 1)).holds (laneEnv (fun _ _ => 0x80000001#32) (fun _ => 0) 0) =
    true := by decide +kernel

/-- A wrong opcode has another normal form: `lshr` and `ashr` by 5 do not join. -/
example : LExpr.beq (rnormE (.lshr (.buf 1) 5)) (rnormE (.ashr (.buf 1) 5)) = false := rfl

/-- The signed and the unsigned maximum do not join. -/
example : LExpr.beq (rnormE (.ac .smax (.buf 1) (.const 0))) (rnormE (.ac .umax (.buf 1) (.const 0))) =
    false := rfl

/-- A shift by a register: the obligation is the IR's `shl` defined (amount below 32). -/
example : ShlvI32.obls = [.bin (.shl false false) (.buf 1) (.buf 2)] := rfl

example : (Obl.bin (.shl false false) (.buf 1) (.buf 2)).holds
    (laneEnv (fun _ _ => 32#32) (fun _ => 0) 0) = false := by decide +kernel

end RjLLVMTest.Obligations
