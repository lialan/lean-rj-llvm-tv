import LeanNanoLlvm.Semantics.Step
import RjIsa.Logic.Cdna5.MemLift.Prog
import RjIsa.Launch

/-!
Both semantics in one environment and in one statement: an LLVM configuration that halts with
an `i32` and a gfx1250 wave whose VGPR 0, lane 0, holds the same bits. Nothing here is proven
about either side; the test is that the two libraries import together and their names do not
clash.
-/

open LeanNanoLlvm.Semantics in
def jointStatement (c : Config) (s : RjIsa.WaveState RjIsa.Logic.Examples.Cdna5.cfg) : Prop :=
  ∃ v m, Terminates c [] (.bv 32 (.value v)) m ∧ s.readCell (.vgpr 0 0) = v

example (s : RjIsa.WaveState RjIsa.Logic.Examples.Cdna5.cfg) (h : s.readCell (.vgpr 0 0) = 7) :
    jointStatement (.halted (.bv 32 (.value 7)) {}) s :=
  ⟨7, {}, .refl _, h⟩
