-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.Definedness
import RjLLVM.LLVM.Text

/-!
# `add3` with `nsw`/`nuw`: the overflow boundary

With flags, an overflowing `add` produces poison, not undefined behaviour (LangRef `add`). A
function that returns that poison still halts: returning poison is defined. The source summary
therefore is `DetHalts poison`, and a TV1 result against any target value would need the target
lane to refine poison, which `TV1Ternary` (value equality) does not allow. Such sources stay
UNKNOWN until poison refinement is in the TV relation.

* `nsw`: `0x7fffffff + 1` overflows (signed): poison; `0x7ffffffe + 1` does not: the sum.
* `nuw`: `0xffffffff + 1` overflows (unsigned): poison; `0xfffffffe + 1` does not.
* the second `add` (no flags) propagates the poison.
-/

namespace RjLLVMTest.Add3Flags

open LeanNanoLlvm LeanNanoLlvm.Semantics RjLLVM.LLVM

def nswSrc : String := "define i32 @add3(i32 %a, i32 %b, i32 %c) {
entry:
  %x = add nsw i32 %a, %b
  %y = add i32 %x, %c
  ret i32 %y
}
"

def nuwSrc : String := "define i32 @add3(i32 %a, i32 %b, i32 %c) {
entry:
  %x = add nuw i32 %a, %b
  %y = add i32 %x, %c
  ret i32 %y
}
"

def nswDef : AST.Definition := ll_def_of% nswSrc "add3"
def nuwDef : AST.Definition := ll_def_of% nuwSrc "add3"

def call (d : AST.Definition) (a b c : BitVec 32) : Config :=
  initCallConfig .modern .default64LE {} ∅ ∅ d
    [.bv 32 (.value a), .bv 32 (.value b), .bv 32 (.value c)]

theorem nsw_overflow (c : BitVec 32) :
    DetOk 3 (call nswDef 0x7fffffff 1 c) (.bv 32 .poison) {} := by det_ok

theorem nsw_edge (c : BitVec 32) :
    DetOk 3 (call nswDef 0x7ffffffe 1 c) (.bv 32 (.value (0x7fffffff + c))) {} := by det_ok

theorem nuw_overflow (c : BitVec 32) :
    DetOk 3 (call nuwDef 0xffffffff 1 c) (.bv 32 .poison) {} := by det_ok

theorem nuw_edge (c : BitVec 32) :
    DetOk 3 (call nuwDef 0xfffffffe 1 c) (.bv 32 (.value (0xffffffff + c))) {} := by det_ok

/-- Overflow under `nsw` is defined: the call halts, and that is its only behaviour. -/
theorem nsw_overflow_defined (c : BitVec 32) : Defined (call nswDef 0x7fffffff 1 c) :=
  ((nsw_overflow c).detHalts (by show MemoryState.WellFormed {}; exact MemoryState.empty_wf)).defined

end RjLLVMTest.Add3Flags
