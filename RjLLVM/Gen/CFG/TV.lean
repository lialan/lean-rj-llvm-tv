-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source
import RjLLVM.Gen.CFG.Target

/-!
# Control flow: the join of the source and the target

`cf_tv` joins the source theorem of a kernel with control flow (`CFKernelSource`, from
`cfSrcAnalyze D dl = some sp`) and the target theorem (`CFKernel`, from
`cfTgtAnalyze sp.params body = some r` and the facts) at the instruction-sequence level, without
the launch:

* the source: every order of the 32 work-items runs to the end, and `out` ends as
  `bufOf (cfOutWords sp bufs args)`: the word of lane `l` is `sp.val` in lane `l`'s environment;
* the target: from every entry state of the body that meets the hypotheses of `cf_kernel_ids`,
  the machine halts, and byte `j` of slot `l` of the output buffer is byte `j` of `sp.val`
  evaluated in the machine's environment of lane `l` (`tgtEnv`).

The join is by values (`joinOk`, `joinOk_sound`): under every assignment of truth values to the
compares of the two selected values, both select a leaf and the two leaves have the same ring
normal form. A divergent branch on the source side (`br i1` with a `phi`, or `select`) and the
EXEC masks on the target side give selections on the same compares (`lit`: the source's
`icmp ult %i, 16` and the machine's `v_cmpx_lt_u32 15, v0` are the same atom with opposite
polarity), so the check is a finite truth table.

A loop whose trip count is an argument gives a fold on both sides (`CExpr.fold`): the join of
two folds (`joinF`, `joinF_sound`) needs the same placeholder and ring-equal trip count, initial
value and step, then joins the bodies; `cf_tvF` takes this join. A failed join is `false`: the
kernel is not validated (UNKNOWN), never a wrong result.
-/

namespace RjLLVM.Gen.CFG

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (dwordByte kernAddr)
open RjLLVM.Gen.Target (argPtr tgtEnv ewBodyBase ewEndBase)
open RjLLVM.Gen.CFG.Target (CTgtResult CFKernel cfTgtAnalyze CFacts cf_kernel)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- **The join of two selected values**: equal values in every environment. -/
theorem eval_eq_of_joinOk {s t : CExpr} (h : joinOk s t = true) (ρ : Env) : s.eval ρ = t.eval ρ := by
  obtain ⟨v, hs, ht⟩ := joinOk_sound h ρ
  simp only [CExpr.eval, hs, ht]

/-- **The join of two values with folds**: equal values in every environment. -/
theorem eval_eq_of_joinF {s t : CExpr} (h : joinF s t = true) (ρ : Env) : s.eval ρ = t.eval ρ := by
  obtain ⟨v, hs, ht⟩ := joinF_sound h ρ
  simp only [CExpr.eval, hs, ht]

/-- **The TV statement of a kernel with control flow** at the instruction-sequence level. -/
def CFTV (D : LeanNanoLlvm.AST.Definition) (dl : LeanNanoLlvm.AST.DataLayout) (sp : CFSpec)
    (body : Array (BitVec 32)) (r : CTgtResult) : Prop :=
  CFKernelSource D dl sp ∧ r.out = sp.out ∧
  ∀ {inp : Inputs}, (∀ k, inp.releases k = []) →
  ∀ {b : BitVec 64} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} (_Pr _Pb _Pe : Isa.cdna5.State cfg → Prop),
    MInv inp b RjLLVM.Fill.prologueCode w0 L st s M → s.pc = b →
    Loaded (ewBodyBase b) body st → Loaded (ewEndBase b body) RjLLVM.Fill.endCode st →
    w0.empty = true →
    (∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) →
    (∀ l < 32, (execOf s).getLsbD l = true) →
    AccessOk L ⟨.read, kernAddr s, r.kargRead⟩ →
    (∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr sp.params M s k, 128⟩) →
    AccessOk L ⟨.write, argPtr sp.params M s sp.out, 128⟩ →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((argPtr sp.params M s sp.out).toNat + 4 * l + j) =
          dwordByte (sp.val.eval (tgtEnv sp.params M s l)) j) ∧
      (∀ x, x < (argPtr sp.params M s sp.out).toNat ∨ (argPtr sp.params M s sp.out).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x)

/-- **`cf_tv`**: the TV statement from the per-kernel checks. -/
theorem cf_tv {D : LeanNanoLlvm.AST.Definition} {dl : LeanNanoLlvm.AST.DataLayout} {sp : CFSpec}
    {body : Array (BitVec 32)} {r : CTgtResult}
    (hsrc : CFKernelSource D dl sp) (hk : CFKernel sp.params body r)
    (hjoin : joinOk sp.val r.val = true) (hout : r.out = sp.out) :
    CFTV D dl sp body r := by
  refine ⟨hsrc, hout, ?_⟩
  intro inp hrel b w0 L st s M Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload hin hw
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ :=
    hk hrel Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload hin (hout ▸ hw)
  rw [hout] at hbytes hframe
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, hframe⟩
  rw [hbytes l hl j hj, eval_eq_of_joinOk hjoin]

/-- **`cf_tvF`**: the TV statement from the per-kernel checks, with the join of folds. -/
theorem cf_tvF {D : LeanNanoLlvm.AST.Definition} {dl : LeanNanoLlvm.AST.DataLayout} {sp : CFSpec}
    {body : Array (BitVec 32)} {r : CTgtResult}
    (hsrc : CFKernelSource D dl sp) (hk : CFKernel sp.params body r)
    (hjoin : joinF sp.val r.val = true) (hout : r.out = sp.out) :
    CFTV D dl sp body r := by
  refine ⟨hsrc, hout, ?_⟩
  intro inp hrel b w0 L st s M Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload hin hw
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ :=
    hk hrel Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload hin (hout ▸ hw)
  rw [hout] at hbytes hframe
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, hframe⟩
  rw [hbytes l hl j hj, eval_eq_of_joinF hjoin]

end RjLLVM.Gen.CFG
