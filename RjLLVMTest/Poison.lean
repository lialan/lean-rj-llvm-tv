-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.Definedness
import RjLLVM.LLVM.Text
import LeanNanoLlvm.Refinement.Refutation.Lemmas

/-!
# Poison, `freeze` and undefined behaviour (plan §3.2, §9)

The source semantics keeps the LangRef cases apart. Each case is checked on the interpreter:

* a shift by at least the bit width gives **poison** (LangRef `shl`/`lshr`/`ashr`), a value, not
  UB: the call still halts and is `Defined`;
* a shift by less than the width gives the value;
* `lshr exact` that shifts out a one bit gives poison;
* `udiv` by zero is **immediate UB**: the call has a `.ub` behaviour, so it is not `Defined`;
* `br` on a poison condition is **UB**;
* `freeze` of a value without poison returns it;
* `freeze` of poison picks an arbitrary value (an oracle draw). The draw is a choice, so the
  deterministic proof route (`DetOk`, `nextChoiceFree`) does not apply: a kernel whose result
  depends on it is UNKNOWN for `rjtv` today (`freeze_poison_not_choiceFree`).
-/

namespace RjLLVMTest.Poison

open LeanNanoLlvm LeanNanoLlvm.Semantics RjLLVM.LLVM

def shiftSrc : String := "define i32 @f(i32 %a, i32 %n) {
entry:
  %x = shl i32 %a, %n
  ret i32 %x
}
"

def exactSrc : String := "define i32 @f(i32 %a, i32 %n) {
entry:
  %x = lshr exact i32 %a, %n
  ret i32 %x
}
"

def udivSrc : String := "define i32 @f(i32 %a, i32 %n) {
entry:
  %x = udiv i32 %a, %n
  ret i32 %x
}
"

def brSrc : String := "define i32 @f(i32 %a, i32 %n) {
entry:
  %s = shl i32 %a, %n
  %c = icmp eq i32 %s, 0
  br i1 %c, label %t, label %e
t:
  ret i32 1
e:
  ret i32 2
}
"

def freezeSrc : String := "define i32 @f(i32 %a, i32 %n) {
entry:
  %s = shl i32 %a, %n
  %x = freeze i32 %s
  ret i32 %x
}
"

def shiftDef : AST.Definition := ll_def_of% shiftSrc "f"
def exactDef : AST.Definition := ll_def_of% exactSrc "f"
def udivDef : AST.Definition := ll_def_of% udivSrc "f"
def brDef : AST.Definition := ll_def_of% brSrc "f"
def freezeDef : AST.Definition := ll_def_of% freezeSrc "f"

def call (d : AST.Definition) (a n : BitVec 32) : Config :=
  initCallConfig .modern .default64LE {} ∅ ∅ d [.bv 32 (.value a), .bv 32 (.value n)]

/-! ## Shifts -/

theorem shl_width (a : BitVec 32) : DetOk 2 (call shiftDef a 32) (.bv 32 .poison) {} := by det_ok

theorem shl_over (a : BitVec 32) : DetOk 2 (call shiftDef a 0xffffffff) (.bv 32 .poison) {} := by
  det_ok

theorem shl_in (a : BitVec 32) : DetOk 2 (call shiftDef a 31) (.bv 32 (.value (a <<< 31))) {} := by
  det_ok

/-- A poison result is not UB: the call is defined. -/
theorem shl_width_defined (a : BitVec 32) : Defined (call shiftDef a 32) :=
  ((shl_width a).detHalts (by show MemoryState.WellFormed {}; exact MemoryState.empty_wf)).defined

theorem lshr_exact_poison : DetOk 2 (call exactDef 1 1) (.bv 32 .poison) {} := by det_ok

theorem lshr_exact_value : DetOk 2 (call exactDef 2 1) (.bv 32 (.value 1)) {} := by det_ok

/-! ## Immediate UB -/

/-- Checked interpreter steps give a star step with an empty trace. -/
theorem DetTo.star : ∀ {n : Nat} {c d : Config}, Config.WellFormed c → DetTo n c d →
    StarStep c [] d
  | 0, c, d, _, h => by cases h; exact .refl c
  | n + 1, c, d, hwf, ⟨hrun, _, hind, hrest⟩ => by
    obtain ⟨st, rfl⟩ : ∃ st, c = .running st := by
      cases c <;> simp_all [isRunning]
    have hs : Step (.running st) (execStep default (.running st)).1
        (execStep default (.running st)).2.1 :=
      execStep_sound (o' := (execStep default (.running st)).2.2) hwf rfl
    have hev : (execStep default (.running st)).1 = none := (hind default).1
    rw [hev] at hs
    simpa using StarStep.step hs (DetTo.star (Step.preserves_wf hwf hs) hrest)

theorem not_defined_of_ub {c : Config} {n : Nat} {msg : String} (hwf : Config.WellFormed c)
    (h : DetTo n c (.ub msg)) : ¬ Defined c := by
  intro hd
  obtain ⟨_, _, _, he⟩ := hd (.ub []) ⟨msg, DetTo.star hwf h⟩
  cases he

theorem udiv_zero_ub (a : BitVec 32) : ∃ msg, DetTo 1 (call udivDef a 0) (.ub msg) :=
  ⟨_, by det_to⟩

theorem udiv_seven_two : DetOk 2 (call udivDef 7 2) (.bv 32 (.value 3)) {} := by det_ok

theorem br_poison_ub (a : BitVec 32) : ∃ msg, DetTo 3 (call brDef a 32) (.ub msg) :=
  ⟨_, by det_to⟩

theorem call_wf (d : AST.Definition) (a n : BitVec 32) : Config.WellFormed (call d a n) :=
  LeanNanoLlvm.Refinement.initCallConfig_wf MemoryState.empty_wf _ _ _ _ _ _ _

/-- Division by zero is UB: the call is not `Defined`. -/
theorem udiv_zero_not_defined (a : BitVec 32) : ¬ Defined (call udivDef a 0) := by
  obtain ⟨_, h⟩ := udiv_zero_ub a
  exact not_defined_of_ub (call_wf _ _ _) h

/-- A branch on poison is UB: the call is not `Defined`. -/
theorem br_poison_not_defined (a : BitVec 32) : ¬ Defined (call brDef a 32) := by
  obtain ⟨_, h⟩ := br_poison_ub a
  exact not_defined_of_ub (call_wf _ _ _) h

/-! ## `freeze` -/

theorem freeze_value (a : BitVec 32) : DetOk 3 (call freezeDef a 1) (.bv 32 (.value (a <<< 1))) {} := by
  det_ok

/-- After the `shl` by 32, the next instruction is `freeze` of poison: an oracle choice. -/
theorem freeze_poison_not_choiceFree (a : BitVec 32) :
    (execStep default (call freezeDef a 32)).2.1.nextChoiceFree = false := by
  kernel_rfl

end RjLLVMTest.Poison
