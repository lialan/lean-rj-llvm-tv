-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Loop
import RjLLVM.Gen.Source.Entry

/-!
# The call of a work-item, with control flow

`cf_analyzed`: what `cfSrcAnalyze D dl = some sp` checked: the declaration facts of the
straight-line class (`Analyzed`, for `sp.toEW`) and the shape `CFShaped` (the entry block, its
decoded instructions, the paths from it).

`cf_entry`: the call of work-item `l` (`laneCall`) starts at the entry block with the decoded
instructions and the argument registers (`initCtx`), as `entry` (`RjLLVM.Gen.Source.Entry`) for
one block; the arguments are bound by the same `bind_go`.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.CFG

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen RjLLVM.Gen.Source
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-- The shape `cfSrcAnalyze` checks: the entry block `blk` of decoded instructions `cs`, whose
paths store `sp.val` to `out`. -/
structure CFShaped (D : Definition) (sp : CFSpec) (argTys : List LlvmType) (blk : Block)
    (cs : List CInstr) : Prop where
  type : D.prototype.type = .function .void argTys false
  blocks : ∃ rest, D.blocks = blk :: rest
  params : paramsOf argTys = some sp.params
  code : decodeAllC blk.code = some cs
  len : D.args.length = sp.params.length
  run : ∃ lp, runCode (walk D lp (cfFuel D)) blk.id blk.terminator.2 cs
    (initCtx 0 D.args sp.params []) [] none = some (sp.out, sp.val)
  wf : sp.wf = true

theorem toEW_wf {sp : CFSpec} (h : sp.wf = true) : sp.toEW.wf = true := by
  simp only [CFSpec.wf, Bool.and_eq_true] at h
  simp [EWSpec.wf, CFSpec.toEW, h.1, LExpr.wf]

theorem cf_analyzed {D : Definition} {dl : DataLayout} {sp : CFSpec}
    (h : cfSrcAnalyze D dl = some sp) :
    Analyzed D dl sp.toEW ∧ ∃ argTys blk cs, CFShaped D sp argTys blk cs := by
  unfold cfSrcAnalyze at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hdl, hsc⟩, hnr⟩, hphi⟩, hat⟩ := hc
    split at h
    · rename_i argTys blk rest hty hbl
      split at h
      · rename_i ps cs hps hcs
        split at h
        · rename_i hlen
          split at h
          · rename_i k v hrun
            split at h
            · rename_i hwf
              cases h
              have hrun' : ∃ lp, runCode (walk D lp (cfFuel D)) blk.id blk.terminator.2 cs
                  (initCtx 0 D.args ps []) [] none = some (k, v) := by
                cases h1 : runCode (walk D false (cfFuel D)) blk.id blk.terminator.2 cs
                    (initCtx 0 D.args ps []) [] none with
                | some r =>
                  rw [h1] at hrun
                  exact ⟨false, by rw [h1]; exact hrun⟩
                | none =>
                  rw [h1] at hrun
                  exact ⟨true, hrun⟩
              exact ⟨⟨hdl, hsc, hnr, hphi, hat, toEW_wf hwf⟩, argTys, blk, cs,
                ⟨hty, ⟨rest, hbl⟩, hps, hcs, by simpa using hlen, hrun', hwf⟩⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **The entry frame.** -/
theorem cf_entry {D : Definition} {dl : DataLayout} {sp : EWSpec} {argTys : List LlvmType}
    {blk : Block} {rest : List Block} {cs : List CInstr}
    (hA : Analyzed D dl sp) (hty : D.prototype.type = .function .void argTys false)
    (hbl : D.blocks = blk :: rest) (hps : paramsOf argTys = some sp.params)
    (hcs : decodeAllC blk.code = some cs) (hlen : D.args.length = sp.params.length)
    (hn8 : sp.params.all (!·.isRsrc) = true)
    {bases : Nat → BitVec 64} (hB : SrcBases sp bases) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) (b : Array MemByte) (l : Fin 32) :
    ∃ st fr, laneCall D dl sp bases bufs args b l.val = .running st ∧
      CSt D dl l.val st fr blk.id blk.terminator.2 cs (memD sp bases bufs b) ∧
      CtxOk sp.params (laneEnv bufs args l) bases l.val (initCtx 0 D.args sp.params [])
        fr.registers := by
  have h8 : ∀ k, isRsrcAt sp.params k = true →
      (D.prototype.argAttrs.getD k []).all attrOk8 = true := by
    intro k hk
    exfalso
    unfold isRsrcAt at hk
    cases hg : sp.params[k]? with
    | none => rw [hg] at hk; cases hk
    | some p =>
      rw [hg] at hk
      have := List.all_eq_true.1 hn8 p (List.mem_of_getElem? hg)
      simp at hk this; rw [hk] at this; cases this
  have hfine : ∀ k, isPtrAt sp.params k = true →
      ArgFine dl (memD sp bases bufs b) (.ptr 1 (.value (basePtr k (bases k)))) := by
    intro k hk
    have h0 : (bases k).toNat ≠ 0 := fun h => hB.nonnull k hk (BitVec.eq_of_toNat_eq (by simpa using h))
    refine Or.inr ⟨_, rfl, ?_, hB.align k hk, _, memOf_get bases _ hk, rfl, rfl, rfl, rfl⟩
    have hn := (DlFacts.of hA.dl).null1
    simp only [DataLayout.getNullPtrValue] at hn
    simp [Pointer.isNull, basePtr, DataLayout.getNullPtrValue, hn, h0]
  obtain ⟨regs, hgo, hctx⟩ := bind_go dl (memD sp bases bufs b) D.prototype.argAttrs hA.attrs
    sp.params bases bufs args l hfine h8 argTys 0 D.args ∅ [] (by simpa using hps) (by simpa using hlen)
    (CtxOk.nil _ _ _ _ _)
  simp only [List.drop_zero] at hgo hctx
  have hlt := paramsOf_length hps
  have hal := argVals_length bases args 0 sp.params
  refine ⟨MachineState.mk [⟨D, blk.id, blk.code, blk.terminator, regs, [], none⟩]
      (memD sp bases bufs b) (laneCfg l.val) dl ∅ ∅ {} [],
    ⟨D, blk.id, blk.code, blk.terminator, regs, [], none⟩, ?_,
    ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hctx⟩
  · simp only [laneCall, initCallConfig, mkEntryFrameWithMem,
      Definition.atVScale_of_hasScalable_false hA.scal, mkEntryFrame, hty, hbl, bindFrameArgs,
      hlt, hal, hlen, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ite_false, hgo,
      splitPhis_decodedC hcs, List.isEmpty_nil, Bool.not_true, applyByValCopies]
    rw [ite_eq_right]
    intro hb
    · simp only [List.any_eq_true] at hb
      obtain ⟨as, has, a, ha, hab⟩ := hb
      have := List.all_eq_true.1 (List.all_eq_true.1 hA.attrs as has) a ha
      cases a <;> simp_all [attrOk]
  · exact (decodeAllC_sound hcs).symm

end RjLLVM.Gen.CFG
