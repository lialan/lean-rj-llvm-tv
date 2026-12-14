-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source
import RjLLVM.Gen.Target
import RjLLVM.Gen.Ring

/-!
# Elementwise kernels at the instruction-sequence level

`ew_seq_tv` joins the generic source theorem and the generic body theorem without the launch
(the ELF parse, the kernel descriptor and the dispatch; another step states the launch as the
named ABI entry assumption). Its per-kernel hypotheses are checks that the kernel evaluates:

* `hsrc : srcAnalyzeX D dl = some (sp, obls)`: the LLVM function computes `sp.expr` in every
  work-item, for the inputs on which every definedness obligation in `obls` holds
  (`ew_kernel_sourceX`). An operation that can give poison (`add nsw`, `shl` by a register,
  `llvm.abs` with `is_int_min_poison`, ...) gives an obligation; it is never dropped. With
  `obls = []` the source theorem holds for every input (`srcAnalyze`, the TV3 path).
* `htgt : tgtAnalyze sp.params body = some r` and `hfacts`: the body, between the common
  prologue and end, stores `r.expr` in every lane (`ew_kernel`, `ew_kernel_ids`).
* `hjoin : rnormE sp.expr = rnormE r.expr`: the two per-lane expressions have the same ring
  normal form, so they are equal in every environment (`eval_eq_of_rnormE_eq`). A different
  normal form gives no theorem (UNKNOWN), never a wrong one.
-/

namespace RjLLVM.Gen.SeqTV

open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source
open RjLLVM.LLVM.Add3K (bufOf)

/-- **The instruction-sequence statement of an elementwise kernel.** For a definition `D`, data
layout `dl`, specification `sp`, obligations `obls`, body `body` and target result `r`:

* the source runs of the 32 work-items, for every launch content on which the obligations hold,
  end with `out = bufOf (outWords sp bufs args)` (`SeqRun`);
* the body's kernel theorem holds for `r` (`EWKernel`);
* the machine writes the source's output parameter, and its per-lane value is the source's in
  every environment. -/
def EWSeq (D : LeanNanoLlvm.AST.Definition) (dl : LeanNanoLlvm.AST.DataLayout) (sp : EWSpec)
    (obls : List Obl) (body : Array (BitVec 32)) (r : TgtResult) : Prop :=
  (∀ bases : Nat → BitVec 64, SrcBases sp bases →
    ∀ (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32), OblsHold obls bufs args →
      ∀ order : List Nat, order.Perm (List.range 32) →
        SeqRun D dl sp bases bufs args order (bufOf (bufs sp.out)) (bufOf (outWords sp bufs args))) ∧
  EWKernel sp.params body r ∧ r.out = sp.out ∧ ∀ ρ, r.expr.eval ρ = sp.expr.eval ρ

/-- **`ew_seq_tv`**: the instruction-sequence statement from the per-kernel checks. -/
theorem ew_seq_tv {D : LeanNanoLlvm.AST.Definition} {dl : LeanNanoLlvm.AST.DataLayout}
    {sp : EWSpec} {obls : List Obl} {body : Array (BitVec 32)} {r : TgtResult}
    (hsrc : srcAnalyzeX D dl = some (sp, obls)) (htgt : tgtAnalyze sp.params body = some r)
    (hfacts : ∀ b, BodyFacts b body 0 r.prog) (hjoin : rnormE sp.expr = rnormE r.expr)
    (hout : r.out = sp.out) : EWSeq D dl sp obls body r :=
  ⟨fun _ hB bufs args hobl order hperm => ew_kernel_sourceX hsrc hB bufs args hobl order hperm,
    ew_kernel htgt hfacts, hout, fun ρ => (eval_eq_of_rnormE_eq hjoin ρ).symm⟩

end RjLLVM.Gen.SeqTV
