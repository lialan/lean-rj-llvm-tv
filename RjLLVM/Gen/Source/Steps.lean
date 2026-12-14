-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source.Analyze
import RjLLVM.LLVM.Load
import RjLLVM.LLVM.Add3Kernel

/-!
# One instruction at a time

Step rules for the instruction shapes of `SInstr`, for any state whose only frame runs the shape
next. Each rule says that the only step of the state is silent and gives its result; it takes
the values of the operands as hypotheses (`regs.get? r = some v`). The rules hold for every
definition, data layout (`dlOk`) and memory: they are the generic part of the source proof.

* `detHalts_exec`: a step the interpreter computes, oracle-independent, from a choice-free
  configuration (`DetTo` with one step);
* `exec_wid`: the work-item call (by `execStep`); `gep_val`: the value of the slot
  `getelementptr` (`exec_gep` in `RjLLVM.Gen.Source.Lane` takes the step);
* `conv_ok`, `bin_ok`: the oracle-free results of `zext`/`sext` and of the binary operations,
  for `Step.conversionOp_leaf_iff` and `Step.intBinaryOp_leaf_iff`;
* the loads and the store use `detHalts_load` and `detHalts_store` (`RjLLVM.LLVM.Load`).
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM

/-! ## A step computed by the interpreter -/

theorem detHalts_exec {v : RegisterValue} {m : MemoryState} {st : MachineState} {c' : Config}
    (hcf : (Config.running st).nextChoiceFree = true)
    (hex : ∀ o, (execStep o (.running st)).1 = none ∧ (execStep o (.running st)).2.1 = c')
    (hwf : Config.WellFormed (.running st))
    (k : Config.WellFormed c' → DetHalts v m c') : DetHalts v m (.running st) :=
  DetTo.detHalts (n := 1) (d := c') hwf
    ⟨rfl, hcf, fun o => ⟨(hex o).1, (hex o).2.trans (hex default).2.symm⟩, (hex default).2⟩ k

/-! ## The data layout -/

structure DlFacts (dl : DataLayout) : Prop where
  le : dl.endianness = .little
  bits32 : dl.typeSizeInBits (.int 32) = 32
  store32 : dl.typeStoreSize (.int 32) = 4
  alloc32 : dl.typeAllocSize (.int 32) = 4
  allocArr : dl.typeAllocSize (.array 4 (.int 8)) = 4
  idx1 : dl.getIndexSizeInBits 1 = 64
  ptr1 : dl.getPointerSizeInBits 1 = 64
  null1 : dl.getNullPtrValue 1 = 0
  ptr8 : dl.getPointerSizeInBits 8 = 128

theorem DlFacts.of {dl : DataLayout} (h : dlOk dl = true) : DlFacts dl := by
  simp only [dlOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## The work-item intrinsic -/

theorem wi_intr (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState) (fmf : FastMathFlags)
    (o : OracleState) (allow : Bool) (attrs : List (List ValueAttr)) (l : Nat)
    (hw : cfg.workItemId? = some (l, 0, 0)) (hl : l < 1024) :
    evalNonAllocIntrinsicExec? dl cfg mem "llvm.amdgcn.workitem.id.x" (.ret (.int 32)) fmf [] o
      allow attrs = some (.ok (.bv 32 (.value (BitVec.ofNat 32 l)), mem, o)) := by
  have h1 : evalVecMemRead? dl cfg mem "llvm.amdgcn.workitem.id.x" (.ret (.int 32)) [] o attrs =
      none := by
    unfold evalVecMemRead?; rfl
  have h2 : evalVecMemWrite? dl cfg mem "llvm.amdgcn.workitem.id.x" [] attrs = none := by
    unfold evalVecMemWrite?; rfl
  have h3 : evalNonAllocLibcall? dl mem "llvm.amdgcn.workitem.id.x" [] = none := by
    unfold evalNonAllocLibcall?; rfl
  have h4 : evalPureIntrinsicExec? cfg "llvm.amdgcn.workitem.id.x" (.ret (.int 32)) fmf [] o =
      some (.ok (.bv 32 (.value (BitVec.ofNat 32 l)), o)) := by
    rcases cfg with ⟨⟩
    simp only at hw
    subst hw
    unfold evalPureIntrinsicExec?
    simp (config := { decide := true }) only [ite_false, ]
    unfold evalPureDetIntrinsic?
    simp only [Option.isSome_some, Bool.and_true, Option.getD_some]
    simp (config := { decide := true }) only [ite_false, ite_true, hl]
    rfl
  unfold evalNonAllocIntrinsicExec?
  simp (config := { decide := true }) only [h1, h2, h3, h4, ite_false, ]
  cases allow <;> rfl

theorem frameDenormalCfg_workItemId (st : MachineState) (fr : CallFrame) :
    (frameDenormalCfg st fr).workItemId? = st.config.workItemId? := by
  unfold frameDenormalCfg
  split <;> split <;> split <;> rfl

theorem applyRet_bv (dl : DataLayout) (mem : MemoryState) (fmf : FastMathFlags) (x : BitVec 32) :
    applyRetFMFAndAttrsPure dl mem (.ret (.int 32)) fmf [] (.bv 32 (.value x)) =
      .ok (.bv 32 (.value x)) := by
  unfold applyRetFMFAndAttrsPure
  cases fmf.any <;> rfl

theorem specLoad_wid (st : MachineState) (m : MemoryState) :
    specLoadOracleCall? st m "llvm.amdgcn.workitem.id.x" [] = none := by
  unfold specLoadOracleCall?; rfl

/-- **The work-item call** `%dst = call i32 @llvm.amdgcn.workitem.id.x()`: binds `l`. -/
theorem exec_wid {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId}
    {fmf : FastMathFlags} {nr : Bool} {site : CallSiteInfo} {l : Nat} (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.wid dst fmf nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hfn : st.functions = ∅) (hdc : st.declarations = ∅)
    (hw : st.config.workItemId? = some (l, 0, 0)) (hl : l < 1024) :
    execStep o (.running st) = (none, .running (st.withFramesAndMemory
      [fr.advance rest (fr.registers.insert (.local_id dst) (.bv 32 (.value (BitVec.ofNat 32 l))))
        fr.frameAllocas] st.memory), o) := by
  have hint := wi_intr st.dataLayout (frameDenormalCfg st fr) st.memory fmf o true []
    l (by rw [frameDenormalCfg_workItemId, hw]) hl
  have hn : RawId.toString widName = "llvm.amdgcn.workitem.id.x" := rfl
  have hal : st.allowLibcallsFor widName = true := by
    simp [MachineState.allowLibcallsFor, hfn, hdc]
  have hia : isAllocLibcall "llvm.amdgcn.workitem.id.x" = false := by decide
  rcases site with ⟨isTail, cc, fnTy, nw⟩
  cases isTail <;>
  simp only [execStep, hf, hc, SInstr.enc, execInstr, tailHidden, hfa, MemoryState.hide,
    MemoryState.unhide, execCallArgs, execCallee, hn, hal, hia, Bool.and_false, Bool.false_eq_true,
    ite_false, specLoad_wid, List.map_nil, hint, ite_self, execAssumeBundles, applyRet_bv,
    finishCallResult]

/-! ## The minimum, maximum and absolute value intrinsics -/

/-- The pure part of a minimum or maximum intrinsic. -/
theorem mm_pure (cfg : SemanticsConfig) (fmf : FastMathFlags) (o : OracleState) (k : MM)
    (x y : BitVec 32) :
    evalPureIntrinsicExec? cfg k.name (.ret (.int 32)) fmf [.bv 32 (.value x), .bv 32 (.value y)] o =
      some (.ok (.bv 32 (.value (k.op.f x y)), o)) := by
  cases k <;>
  · unfold evalPureIntrinsicExec?
    simp (config := { decide := true }) only [MM.name, ite_false, ite_true]
    simp [liftBinaryPure, ACOp.f, MM.op, smaxV_eq, sminV_eq, umaxV_eq, uminV_eq]
    rfl


/-- The pure part of `llvm.abs.i32`. -/
theorem abs_pure (cfg : SemanticsConfig) (fmf : FastMathFlags) (o : OracleState) (p : Bool)
    (x : BitVec 32) (hx : p = true → x ≠ BitVec.intMin 32) :
    evalPureIntrinsicExec? cfg "llvm.abs.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 1 (.value (BitVec.ofBool p))] o =
      some (.ok (.bv 32 (.value (smaxV (0 - x) x)), o)) := by
  unfold evalPureIntrinsicExec?
  simp (config := { decide := true }) only [ite_false, ite_true]
  rw [abs_eq]
  cases p
  · simp [liftUnaryPure]; rfl
  · have hne := hx rfl
    simp only [BitVec.ofBool_true]
    split
    · rename_i v ip heq
      simp only [List.cons.injEq, and_true] at heq
      obtain ⟨rfl, hip⟩ := heq
      cases hip
      have hb : (x == BitVec.intMin 32) = false := by simpa using hne
      simp only [liftUnaryPure, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl
    · rename_i h
      exact absurd rfl (h _ _)

theorem mm_intr_smin (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (fmf : FastMathFlags) (o : OracleState) (allow : Bool) (attrs : List (List ValueAttr))
    (x y : BitVec 32) :
    evalNonAllocIntrinsicExec? dl cfg mem "llvm.smin.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o allow attrs =
      some (.ok (.bv 32 (.value (MM.smin.op.f x y)), mem, o)) := by
  have h4 : evalPureIntrinsicExec? cfg "llvm.smin.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o = some (.ok (.bv 32 (.value (MM.smin.op.f x y)), o)) :=
    mm_pure cfg fmf o .smin x y
  have h1 : evalVecMemRead? dl cfg mem "llvm.smin.i32" (.ret (.int 32))
      [.bv 32 (.value x), .bv 32 (.value y)] o attrs = none := by
    unfold evalVecMemRead?; rfl
  have h2 : evalVecMemWrite? dl cfg mem "llvm.smin.i32" [.bv 32 (.value x), .bv 32 (.value y)]
      attrs = none := by
    unfold evalVecMemWrite?; rfl
  have h3 : evalNonAllocLibcall? dl mem "llvm.smin.i32" [.bv 32 (.value x), .bv 32 (.value y)] =
      none := by
    unfold evalNonAllocLibcall?; rfl
  unfold evalNonAllocIntrinsicExec?
  simp (config := { decide := true }) only [h1, h2, h3, h4, ite_false]
  cases allow <;> rfl

theorem mm_intr_smax (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (fmf : FastMathFlags) (o : OracleState) (allow : Bool) (attrs : List (List ValueAttr))
    (x y : BitVec 32) :
    evalNonAllocIntrinsicExec? dl cfg mem "llvm.smax.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o allow attrs =
      some (.ok (.bv 32 (.value (MM.smax.op.f x y)), mem, o)) := by
  have h4 : evalPureIntrinsicExec? cfg "llvm.smax.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o = some (.ok (.bv 32 (.value (MM.smax.op.f x y)), o)) :=
    mm_pure cfg fmf o .smax x y
  have h1 : evalVecMemRead? dl cfg mem "llvm.smax.i32" (.ret (.int 32))
      [.bv 32 (.value x), .bv 32 (.value y)] o attrs = none := by
    unfold evalVecMemRead?; rfl
  have h2 : evalVecMemWrite? dl cfg mem "llvm.smax.i32" [.bv 32 (.value x), .bv 32 (.value y)]
      attrs = none := by
    unfold evalVecMemWrite?; rfl
  have h3 : evalNonAllocLibcall? dl mem "llvm.smax.i32" [.bv 32 (.value x), .bv 32 (.value y)] =
      none := by
    unfold evalNonAllocLibcall?; rfl
  unfold evalNonAllocIntrinsicExec?
  simp (config := { decide := true }) only [h1, h2, h3, h4, ite_false]
  cases allow <;> rfl

theorem mm_intr_umin (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (fmf : FastMathFlags) (o : OracleState) (allow : Bool) (attrs : List (List ValueAttr))
    (x y : BitVec 32) :
    evalNonAllocIntrinsicExec? dl cfg mem "llvm.umin.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o allow attrs =
      some (.ok (.bv 32 (.value (MM.umin.op.f x y)), mem, o)) := by
  have h4 : evalPureIntrinsicExec? cfg "llvm.umin.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o = some (.ok (.bv 32 (.value (MM.umin.op.f x y)), o)) :=
    mm_pure cfg fmf o .umin x y
  have h1 : evalVecMemRead? dl cfg mem "llvm.umin.i32" (.ret (.int 32))
      [.bv 32 (.value x), .bv 32 (.value y)] o attrs = none := by
    unfold evalVecMemRead?; rfl
  have h2 : evalVecMemWrite? dl cfg mem "llvm.umin.i32" [.bv 32 (.value x), .bv 32 (.value y)]
      attrs = none := by
    unfold evalVecMemWrite?; rfl
  have h3 : evalNonAllocLibcall? dl mem "llvm.umin.i32" [.bv 32 (.value x), .bv 32 (.value y)] =
      none := by
    unfold evalNonAllocLibcall?; rfl
  unfold evalNonAllocIntrinsicExec?
  simp (config := { decide := true }) only [h1, h2, h3, h4, ite_false]
  cases allow <;> rfl

theorem mm_intr_umax (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState)
    (fmf : FastMathFlags) (o : OracleState) (allow : Bool) (attrs : List (List ValueAttr))
    (x y : BitVec 32) :
    evalNonAllocIntrinsicExec? dl cfg mem "llvm.umax.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o allow attrs =
      some (.ok (.bv 32 (.value (MM.umax.op.f x y)), mem, o)) := by
  have h4 : evalPureIntrinsicExec? cfg "llvm.umax.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o = some (.ok (.bv 32 (.value (MM.umax.op.f x y)), o)) :=
    mm_pure cfg fmf o .umax x y
  have h1 : evalVecMemRead? dl cfg mem "llvm.umax.i32" (.ret (.int 32))
      [.bv 32 (.value x), .bv 32 (.value y)] o attrs = none := by
    unfold evalVecMemRead?; rfl
  have h2 : evalVecMemWrite? dl cfg mem "llvm.umax.i32" [.bv 32 (.value x), .bv 32 (.value y)]
      attrs = none := by
    unfold evalVecMemWrite?; rfl
  have h3 : evalNonAllocLibcall? dl mem "llvm.umax.i32" [.bv 32 (.value x), .bv 32 (.value y)] =
      none := by
    unfold evalNonAllocLibcall?; rfl
  unfold evalNonAllocIntrinsicExec?
  simp (config := { decide := true }) only [h1, h2, h3, h4, ite_false]
  cases allow <;> rfl

/-- **The minimum and maximum intrinsics** on `i32` values. -/
theorem mm_intr (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState) (fmf : FastMathFlags)
    (o : OracleState) (allow : Bool) (attrs : List (List ValueAttr)) (k : MM) (x y : BitVec 32) :
    evalNonAllocIntrinsicExec? dl cfg mem k.name (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 32 (.value y)] o allow attrs =
      some (.ok (.bv 32 (.value (k.op.f x y)), mem, o)) := by
  cases k
  · exact mm_intr_smin dl cfg mem fmf o allow attrs x y
  · exact mm_intr_smax dl cfg mem fmf o allow attrs x y
  · exact mm_intr_umin dl cfg mem fmf o allow attrs x y
  · exact mm_intr_umax dl cfg mem fmf o allow attrs x y

theorem abs_intr (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState) (fmf : FastMathFlags)
    (o : OracleState) (allow : Bool) (attrs : List (List ValueAttr)) (p : Bool) (x : BitVec 32)
    (hx : p = true → x ≠ BitVec.intMin 32) :
    evalNonAllocIntrinsicExec? dl cfg mem "llvm.abs.i32" (.ret (.int 32)) fmf
      [.bv 32 (.value x), .bv 1 (.value (BitVec.ofBool p))] o allow attrs =
      some (.ok (.bv 32 (.value (smaxV (0 - x) x)), mem, o)) := by
  have h4 := abs_pure cfg fmf o p x hx
  have h1 : evalVecMemRead? dl cfg mem "llvm.abs.i32" (.ret (.int 32))
      [.bv 32 (.value x), .bv 1 (.value (BitVec.ofBool p))] o attrs = none := by
    unfold evalVecMemRead?; rfl
  have h2 : evalVecMemWrite? dl cfg mem "llvm.abs.i32"
      [.bv 32 (.value x), .bv 1 (.value (BitVec.ofBool p))] attrs = none := by
    unfold evalVecMemWrite?; rfl
  have h3 : evalNonAllocLibcall? dl mem "llvm.abs.i32"
      [.bv 32 (.value x), .bv 1 (.value (BitVec.ofBool p))] = none := by
    unfold evalNonAllocLibcall?; rfl
  unfold evalNonAllocIntrinsicExec?
  simp (config := { decide := true }) only [h1, h2, h3, h4, ite_false]
  cases allow <;> rfl


/-- An operand's expression evaluates to its leaf value. -/
theorem opnd_exec {dl : DataLayout} {cfg : SemanticsConfig} {regs : AssocMap Identifier RegisterValue}
    {mem : MemoryState} {a : Opnd} {v : RegisterValue} (o : OracleState)
    (h : evalPureLeafExp? dl cfg regs mem (.int 32) a.exp = some (.ok v)) :
    execExp dl cfg regs mem (.int 32) a.exp o = .ok (v, mem, o) := by
  cases a with
  | reg r =>
    simp only [Opnd.exp, evalPureLeafExp?] at h ⊢
    unfold execExp
    split at h <;> simp_all
  | imm x =>
    simp only [Opnd.exp, evalPureLeafExp?, Option.some.injEq, Except.ok.injEq] at h ⊢
    subst h
    rfl


/-- **A minimum or maximum call** `%dst = call i32 @llvm.<k>.i32(a, b)`: binds `k.op.f x y`, in
any function tables where the call is the semantics' intrinsic (`hal`: the tables neither define
the name nor declare it `nobuiltin`). -/
theorem exec_mmL {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId} {k : MM}
    {fmf : FastMathFlags} {a b : Opnd} {nr : Bool} {site : CallSiteInfo} {x y : BitVec 32}
    (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.mm dst k fmf a b nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hal : st.allowLibcallsFor (.name k.name) = true)
    (ha : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) a.exp =
      some (.ok (.bv 32 (.value x))))
    (hb : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) b.exp =
      some (.ok (.bv 32 (.value y)))) :
    execStep o (.running st) = (none, .running (st.withFramesAndMemory
      [fr.advance rest (fr.registers.insert (.local_id dst) (.bv 32 (.value (k.op.f x y))))
        fr.frameAllocas] st.memory), o) := by
  have hint := mm_intr st.dataLayout (frameDenormalCfg st fr) st.memory fmf o true [[], []] k x y
  have hn : RawId.toString (.name k.name) = k.name := rfl
  have hia : isAllocLibcall k.name = false := by cases k <;> decide
  have hsl : specLoadOracleCall? st st.memory k.name
      [.bv 32 (.value x), .bv 32 (.value y)] = none := by
    cases k <;> (unfold specLoadOracleCall?; rfl)
  have hat : ∀ m v, applyValueAttrsPure st.dataLayout m (.int 32) v (byvalDeferredAttrs []) =
      .ok v := fun _ _ => rfl
  rcases site with ⟨isTail, cc, fnTy, nw⟩
  cases isTail <;>
  simp only [execStep, hf, hc, SInstr.enc, execInstr, tailHidden, hfa, MemoryState.hide,
    MemoryState.unhide, execCallArgs, opnd_exec o (ha _ _ _), opnd_exec o (hb _ _ _), hat,
    execCallee, hn, hal, hia,
    Bool.and_false, Bool.false_eq_true, ite_false, hsl, List.map_cons, List.map_nil, hint, ite_self,
    execAssumeBundles, applyRet_bv, finishCallResult]

/-- `exec_mmL` with empty function tables. -/
theorem exec_mm {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId} {k : MM}
    {fmf : FastMathFlags} {a b : Opnd} {nr : Bool} {site : CallSiteInfo} {x y : BitVec 32}
    (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.mm dst k fmf a b nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hfn : st.functions = ∅) (hdc : st.declarations = ∅)
    (ha : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) a.exp =
      some (.ok (.bv 32 (.value x))))
    (hb : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) b.exp =
      some (.ok (.bv 32 (.value y)))) :
    execStep o (.running st) = (none, .running (st.withFramesAndMemory
      [fr.advance rest (fr.registers.insert (.local_id dst) (.bv 32 (.value (k.op.f x y))))
        fr.frameAllocas] st.memory), o) :=
  exec_mmL o hf hc hfa (by simp [MachineState.allowLibcallsFor, hfn, hdc]) ha hb


/-- **An absolute value call** `%dst = call i32 @llvm.abs.i32(a, i1 p)`: binds `smax (0 - x) x`,
when `p` is false or `x` is not the minimum, in any function tables where the call is the
semantics' intrinsic (`hal`). -/
theorem exec_absL {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId}
    {fmf : FastMathFlags} {a : Opnd} {p : Bool} {nr : Bool} {site : CallSiteInfo} {x : BitVec 32}
    (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.abs dst fmf a p nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hal : st.allowLibcallsFor absName = true)
    (ha : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) a.exp =
      some (.ok (.bv 32 (.value x))))
    (hx : p = true → x ≠ BitVec.intMin 32) :
    execStep o (.running st) = (none, .running (st.withFramesAndMemory
      [fr.advance rest (fr.registers.insert (.local_id dst) (.bv 32 (.value (smaxV (0 - x) x))))
        fr.frameAllocas] st.memory), o) := by
  have hint := abs_intr st.dataLayout (frameDenormalCfg st fr) st.memory fmf o true [[], []] p x hx
  have hn : RawId.toString absName = "llvm.abs.i32" := rfl
  have hia : isAllocLibcall "llvm.abs.i32" = false := by decide
  have hsl : specLoadOracleCall? st st.memory "llvm.abs.i32"
      [.bv 32 (.value x), .bv 1 (.value (BitVec.ofBool p))] = none := by
    unfold specLoadOracleCall?; rfl
  have hat : ∀ m v, applyValueAttrsPure st.dataLayout m (.int 32) v (byvalDeferredAttrs []) =
      .ok v := fun _ _ => rfl
  have hat1 : ∀ m v, applyValueAttrsPure st.dataLayout m (.int 1) v (byvalDeferredAttrs []) =
      .ok v := fun _ _ => rfl
  have hb : ∀ m, execExp st.dataLayout st.config fr.registers m (.int 1) (.bool p) o =
      .ok (.bv 1 (.value (BitVec.ofBool p)), m, o) := fun _ => rfl
  rcases site with ⟨isTail, cc, fnTy, nw⟩
  cases isTail <;>
  simp only [execStep, hf, hc, SInstr.enc, execInstr, tailHidden, hfa, MemoryState.hide,
    MemoryState.unhide, execCallArgs, opnd_exec o (ha _ _ _), hb, hat, hat1,
    execCallee, hn, hal, hia,
    Bool.and_false, Bool.false_eq_true, ite_false, hsl, List.map_cons, List.map_nil, hint, ite_self,
    execAssumeBundles, applyRet_bv, finishCallResult]

/-- `exec_absL` with empty function tables. -/
theorem exec_abs {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId}
    {fmf : FastMathFlags} {a : Opnd} {p : Bool} {nr : Bool} {site : CallSiteInfo} {x : BitVec 32}
    (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.abs dst fmf a p nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hfn : st.functions = ∅) (hdc : st.declarations = ∅)
    (ha : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) a.exp =
      some (.ok (.bv 32 (.value x))))
    (hx : p = true → x ≠ BitVec.intMin 32) :
    execStep o (.running st) = (none, .running (st.withFramesAndMemory
      [fr.advance rest (fr.registers.insert (.local_id dst) (.bv 32 (.value (smaxV (0 - x) x))))
        fr.frameAllocas] st.memory), o) :=
  exec_absL o hf hc hfa (by simp [MachineState.allowLibcallsFor, hfn, hdc]) ha hx

/-! ## The slot `getelementptr` -/

/-- Pointer parameter `k` at base `B` (allocation `k + 1`). -/
def basePtr (k : Nat) (B : BitVec 64) : Pointer := { prov := .concrete (k + 1), addrWidth := 64, addr := B }
/-- The pointer to word `l` of pointer parameter `k`. -/
def slotP (k : Nat) (B : BitVec 64) (l : Nat) : Pointer :=
  { prov := .concrete (k + 1), addrWidth := 64, addr := B + BitVec.ofNat 64 (4 * l) }

theorem small_facts : ∀ l : Fin 32,
    BitVec.smulOverflow (BitVec.ofNat 64 l.val) (BitVec.ofNat 64 4) = false ∧
    BitVec.umulOverflow (BitVec.ofNat 64 l.val) (BitVec.ofNat 64 4) = false ∧
    (BitVec.ofNat 64 (4 * l.val)).msb = false ∧
    BitVec.saddOverflow 0#64 (BitVec.ofNat 64 (4 * l.val)) = false ∧
    BitVec.uaddOverflow 0#64 (BitVec.ofNat 64 (4 * l.val)) = false ∧
    BitVec.ofNat 64 l.val * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * l.val) := by decide

theorem ptrAdd (mem : MemoryState) (flags : GEPFlags) (k : Nat) (B : BitVec 64) (l : Nat) (mo : MemoryObject)
    (hl : l < 32) (hB : B.toNat + 128 ≤ 2 ^ 64)
    (hobj : mem.resolveObject? (basePtr k B) = some mo) (hbase : mo.baseAddr = B.toNat) (hsize : mo.size = 128) :
    (computeScaledPtrAdd mem flags (.value (basePtr k B)) (.value (BitVec.ofNat 64 l)) 4 (.value 0)).1 =
      .value (slotP k B l) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := small_facts ⟨l, hl⟩
  simp only at h1 h2 h3 h4 h5 h6
  unfold computeScaledPtrAdd computePtrAddStep
  have hoff : (BitVec.ofNat 64 (4 * l)).toNat = 4 * l := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hadd : (B + BitVec.ofNat 64 (4 * l)).toNat = B.toNat + 4 * l := by
    rw [BitVec.toNat_add, hoff]; exact Nat.mod_eq_of_lt (by omega)
  have hu : B.uaddOverflow (BitVec.ofNat 64 (4 * l)) = false := by
    simp only [BitVec.uaddOverflow, hoff]; simp; omega
  have hlt : ¬ (B + BitVec.ofNat 64 (4 * l) < B) := by
    rw [BitVec.lt_def, hadd]; omega
  have hshr : B.toNat >>> 64 = 0 := Nat.shiftRight_eq_zero _ _ B.isLt
  have hin1 : mo.inBounds B.toNat = true := by
    simp [MemoryObject.inBounds, hbase]
  have hin2 : mo.inBounds (B + BitVec.ofNat 64 (4 * l)).toNat = true := by
    simp [MemoryObject.inBounds, hbase, hsize, hadd]; omega
  simp only [basePtr] at hobj
  simp (config := { decide := true }) only [h1, h2, h3, h4, h5, h6, ite_false, Bool.and_false,
    Bool.false_eq_true, Bool.not_false, ite_true, basePtr, BitVec.truncate_eq_setWidth,
    BitVec.setWidth_eq, hu, hlt, decide_false, hshr, Nat.zero_shiftLeft, Nat.zero_or,
    BitVec.ofNat_toNat, hobj, hin1, hin2, Bool.not_true, Bool.false_and, Bool.and_true, Bool.true_and]
  by_cases hl0 : l = 0
  · subst hl0; simp [slotP]
  · have : (BitVec.ofNat 64 (4 * l) == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h; have := congrArg BitVec.toNat h; rw [hoff] at this; simp at this; omega
    have h4' : BitVec.saddOverflow (0 : BitVec 64) (BitVec.ofNat 64 (4 * l)) = false := h4
    have h5' : BitVec.uaddOverflow (0 : BitVec 64) (BitVec.ofNat 64 (4 * l)) = false := h5
    simp only [this, Bool.false_eq_true, ite_false, h4', h5', Bool.and_false, ite_self]
    cases flags.inbounds <;> rfl

theorem gep_val (dl : DataLayout) (hidx : dl.getIndexSizeInBits 1 = 64) (bt : LlvmType)
    (hbt : dl.typeAllocSize bt = 4) (mem : MemoryState) (flags : GEPFlags) (k : Nat) (B : BitVec 64)
    (l : Nat) (mo : MemoryObject) (w : Nat) (x : BitVec w)
    (hcan : canonicalizeGEPIndex 64 flags (.bv w (.value x)) = .value (BitVec.ofNat 64 l))
    (hl : l < 32) (hB : B.toNat + 128 ≤ 2 ^ 64)
    (hobj : mem.resolveObject? (basePtr k B) = some mo) (hbase : mo.baseAddr = B.toNat) (hsize : mo.size = 128) :
    evalGEPValuesPure dl mem flags bt (.ptr 1) (.ptr 1 (.value (basePtr k B))) [.bv w (.value x)] =
      .ok (.ptr 1 (.value (slotP k B l))) := by
  have hpa := ptrAdd mem flags k B l mo hl hB hobj hbase hsize
  unfold evalGEPValuesPure
  simp only [LlvmType.scalarType, evalGEPValuesPure.stepIdxs, hbt, ite_true, List.headD_cons]
  show Except.ok (RegisterValue.ptr 1 (computeScaledPtrAdd mem flags (PoisonOr.value (basePtr k B))
      (canonicalizeGEPIndex (dl.getIndexSizeInBits 1) flags (RegisterValue.bv w (PoisonOr.value x))) 4
      (PoisonOr.value 0#(dl.getIndexSizeInBits 1))).fst) = _
  generalize dl.getIndexSizeInBits 1 = W at hidx ⊢
  subst hidx
  rw [hcan]
  exact congrArg (fun p => Except.ok (RegisterValue.ptr 1 p)) hpa

theorem small_facts2 : ∀ l : Fin 32,
    (BitVec.ofNat 32 l.val).msb = false ∧
    BitVec.setWidth 64 (BitVec.ofNat 32 l.val) = BitVec.ofNat 64 l.val ∧
    BitVec.signExtend 64 (BitVec.ofNat 32 l.val) = BitVec.ofNat 64 l.val := by decide

theorem can64 (flags : GEPFlags) (l : Nat) :
    canonicalizeGEPIndex 64 flags (.bv 64 (.value (BitVec.ofNat 64 l))) =
      .value (BitVec.ofNat 64 l) := rfl

theorem can32 (flags : GEPFlags) (l : Nat) (hl : l < 32) :
    canonicalizeGEPIndex 64 flags (.bv 32 (.value (BitVec.ofNat 32 l))) =
      .value (BitVec.ofNat 64 l) := by
  obtain ⟨-, -, h⟩ := small_facts2 ⟨l, hl⟩
  unfold canonicalizeGEPIndex
  simp only at h
  simp [h]

/-! ## `zext`/`sext` of the work-item id -/

theorem conv_ok (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState) (op : ConversionOp)
    (hop : extOk op = true) (l : Nat) (hl : l < 32) (o : OracleState) :
    evalConversionExec dl cfg mem op (.int 32) (.bv 32 (.value (BitVec.ofNat 32 l))) (.int 64) o =
      .ok (.bv 64 (.value (BitVec.ofNat 64 l)), mem, o) := by
  obtain ⟨h1, h2, h3⟩ := small_facts2 ⟨l, hl⟩
  simp only at h1 h2 h3
  cases op <;> simp [extOk] at hop
  · unfold evalConversionExec evalConversionNoMem
    simp [LlvmType.scalarType, liftUnaryPure, zext, zext?, h1, h2, bind, Except.bind, pure,
      Except.pure]
  · unfold evalConversionExec evalConversionNoMem
    simp [LlvmType.scalarType, liftUnaryPure, sext, sext?, h3, bind, Except.bind, pure,
      Except.pure]


/-! ## Binary operations -/

theorem shiftAmt_lt {bo : Opnd} {k : Nat} (h : shiftAmt bo = some k) : k < 32 := by
  cases bo with
  | reg r => simp [shiftAmt] at h
  | imm x =>
    simp only [shiftAmt] at h
    split at h
    · cases h; omega
    · cases h

/-- A defined `if … then poison else w` is `w`. -/
theorem pv_ite {α : Type} {c : Prop} [Decidable c] {w : PoisonOr α} {v : α}
    (h : (if c then PoisonOr.poison else w) = PoisonOr.value v) : w = PoisonOr.value v := by
  split at h
  · exact absurd h (PoisonOr.poison_ne_value _)
  · exact h

theorem amt_lt {y : BitVec 32} (h : ¬ (y ≥ BitVec.ofNat 32 32)) : y.toNat < 32 := by
  simp only [ge_iff_le, BitVec.le_def, BitVec.toNat_ofNat] at h; omega

theorem add_res {x y v : BitVec 32} {f : NoWrapFlags}
    (h : add (.value x) (.value y) f = .value v) : v = x + y := by
  simp only [add, PoisonOr.value_bind] at h
  exact (PoisonOr.value_inj.mp (pv_ite (pv_ite h))).symm

theorem sub_res {x y v : BitVec 32} {f : NoWrapFlags}
    (h : sub (.value x) (.value y) f = .value v) : v = x - y := by
  simp only [sub, PoisonOr.value_bind] at h
  exact (PoisonOr.value_inj.mp (pv_ite (pv_ite h))).symm

theorem mul_res {x y v : BitVec 32} {f : NoWrapFlags}
    (h : mul (.value x) (.value y) f = .value v) : v = x * y := by
  simp only [mul, PoisonOr.value_bind] at h
  exact (PoisonOr.value_inj.mp (pv_ite (pv_ite h))).symm

theorem or_res {x y v : BitVec 32} {f : DisjointFlag}
    (h : LeanNanoLlvm.Semantics.or (.value x) (.value y) f = .value v) : v = x ||| y := by
  simp only [LeanNanoLlvm.Semantics.or, PoisonOr.value_bind] at h
  exact (PoisonOr.value_inj.mp (pv_ite h)).symm

theorem shl_res {x y v : BitVec 32} {f : NoWrapFlags}
    (h : shl (.value x) (.value y) f = .value v) : y.toNat < 32 ∧ v = x <<< y.toNat := by
  simp only [shl, PoisonOr.value_bind] at h
  split at h
  · exact absurd h (PoisonOr.poison_ne_value _)
  · rename_i hy
    exact ⟨amt_lt hy, (PoisonOr.value_inj.mp (pv_ite (pv_ite h))).symm.trans
      BitVec.shiftLeft_eq'⟩

theorem lshr_res {x y v : BitVec 32} {f : ExactFlag}
    (h : lshr (.value x) (.value y) f = .value v) : y.toNat < 32 ∧ v = x >>> y.toNat := by
  simp only [lshr, PoisonOr.value_bind] at h
  split at h
  · exact absurd h (PoisonOr.poison_ne_value _)
  · rename_i hy
    exact ⟨amt_lt hy, (PoisonOr.value_inj.mp (pv_ite h)).symm.trans
      (BitVec.ushiftRight_eq' _ _)⟩

theorem ashr_res {x y v : BitVec 32} {f : ExactFlag}
    (h : ashr (.value x) (.value y) f = .value v) : y.toNat < 32 ∧ v = x.sshiftRight y.toNat := by
  simp only [ashr, PoisonOr.value_bind] at h
  split at h
  · exact absurd h (PoisonOr.poison_ne_value _)
  · rename_i hy
    exact ⟨amt_lt hy, (PoisonOr.value_inj.mp (pv_ite h)).symm⟩

theorem shl_nf {x y : BitVec 32} (hy : y.toNat < 32) :
    shl (.value x) (.value y) {} = .value (x <<< y.toNat) := by
  have : ¬ (y ≥ BitVec.ofNat 32 32) := by
    simp only [ge_iff_le, BitVec.le_def, BitVec.toNat_ofNat]; omega
  simp [shl, this, BitVec.shiftLeft_eq']; rfl

theorem lshr_nf {x y : BitVec 32} (hy : y.toNat < 32) :
    lshr (.value x) (.value y) {} = .value (x >>> y.toNat) := by
  have : ¬ (y ≥ BitVec.ofNat 32 32) := by
    simp only [ge_iff_le, BitVec.le_def, BitVec.toNat_ofNat]; omega
  simp [lshr, this, BitVec.ushiftRight_eq']; rfl

theorem ashr_nf {x y : BitVec 32} (hy : y.toNat < 32) :
    ashr (.value x) (.value y) {} = .value (x.sshiftRight y.toNat) := by
  have : ¬ (y ≥ BitVec.ofNat 32 32) := by
    simp only [ge_iff_le, BitVec.le_def, BitVec.toNat_ofNat]; omega
  simp [ashr, this, BitVec.sshiftRight']; rfl

/-- A defined result is the value of `r`: the `IntW` is a value. -/
theorem defOk_val {op : IntBinaryOp} {x y : BitVec 32} {r : IntW 32}
    (he : evalIntBinaryScalarPure op (.bv 32 (.value x)) (.bv 32 (.value y)) = .ok (.bv 32 r))
    (hd : defOk op x y = true) : ∃ v, r = .value v := by
  unfold defOk at hd
  rw [he] at hd
  cases r using PoisonOr.casesOn' with
  | value v => exact ⟨v, rfl⟩
  | poison => simp at hd

/-- The shift amount of an accepted shift is below 32 when the operation is defined, or when
the amount is a constant. -/
theorem amt_imm {bo : Opnd} {k : Nat} {y : BitVec 32} (hk : shiftAmt bo = some k)
    (hbo : ∀ k, shiftAmt bo = some k → y = BitVec.ofNat 32 k) : y.toNat = k := by
  have := shiftAmt_lt hk
  rw [hbo k hk, BitVec.toNat_ofNat]; omega

/-- The value of an accepted shift expression `e`, for an amount `y < 32`. -/
theorem shift_e (mk : LExpr → Nat → LExpr) (mkv : LExpr → LExpr → LExpr)
    (g : BitVec 32 → Nat → BitVec 32) {ea eb e : LExpr} {bo : Opnd} {ρ : Env}
    (hk : ∀ a k, (mk a k).eval ρ = g (a.eval ρ) k)
    (hv : ∀ a b, (mkv a b).eval ρ = g (a.eval ρ) ((b.eval ρ).toNat % 32))
    (h : (match bo with
      | .imm _ => (shiftAmt bo).map (mk ea ·)
      | .reg _ => some (mkv ea (LExpr.stripMask eb))) = some e)
    (hbo : ∀ k, shiftAmt bo = some k → eb.eval ρ = BitVec.ofNat 32 k)
    (hy : (eb.eval ρ).toNat < 32) : e.eval ρ = g (ea.eval ρ) (eb.eval ρ).toNat := by
  cases bo with
  | imm x =>
    simp only at h
    obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hk, amt_imm hk' hbo]
  | reg r =>
    simp only [Option.some.injEq] at h; subst h
    rw [hv, LExpr.stripMask_mod, Nat.mod_eq_of_lt hy]

/-- An accepted shift without an obligation has a constant amount below 32. -/
theorem shift_amt_nf {mk : LExpr → Nat → LExpr} {mkv : LExpr → LExpr → LExpr} {ea eb e : LExpr}
    {bo : Opnd} {ρ : Env}
    (h : (match bo with
      | .imm _ => (shiftAmt bo).map (mk ea ·)
      | .reg _ => some (mkv ea (LExpr.stripMask eb))) = some e)
    (hbo : ∀ k, shiftAmt bo = some k → eb.eval ρ = BitVec.ofNat 32 k)
    (hreg : ∀ r, bo ≠ .reg r) : (eb.eval ρ).toNat < 32 := by
  cases bo with
  | imm x =>
    simp only at h
    obtain ⟨k, hk', rfl⟩ := Option.map_eq_some_iff.mp h
    rw [amt_imm hk' hbo]; exact shiftAmt_lt hk'
  | reg r => exact absurd rfl (hreg r)

theorem bin_ok (op : IntBinaryOp) (ea eb e : LExpr) (bo : Opnd) (ρ : Env)
    (h : absBin op ea eb bo = some e)
    (hbo : ∀ k, shiftAmt bo = some k → eb.eval ρ = BitVec.ofNat 32 k)
    (hdef : needsObl op bo = true → defOk op (ea.eval ρ) (eb.eval ρ) = true) :
    evalIntBinaryScalarPure op (.bv 32 (.value (ea.eval ρ))) (.bv 32 (.value (eb.eval ρ))) =
      .ok (.bv 32 (.value (e.eval ρ))) := by
  cases op with
  | add nuw nsw =>
    simp only [absBin, Option.some.injEq] at h; subst h
    have hev : evalIntBinaryScalarPure (.add nuw nsw) (.bv 32 (.value (ea.eval ρ)))
        (.bv 32 (.value (eb.eval ρ))) = .ok (.bv 32 (add (.value (ea.eval ρ)) (.value (eb.eval ρ))
          { nuw := nuw, nsw := nsw })) := by simp [evalIntBinaryScalarPure]
    rw [hev]
    by_cases hn : (nuw || nsw) = true
    · obtain ⟨v, hv⟩ := defOk_val hev (hdef (by simpa [needsObl] using hn))
      rw [hv, add_res hv]; rfl
    · cases nuw <;> cases nsw <;> simp at hn; rfl
  | sub nuw nsw =>
    simp only [absBin, Option.some.injEq] at h; subst h
    have hev : evalIntBinaryScalarPure (.sub nuw nsw) (.bv 32 (.value (ea.eval ρ)))
        (.bv 32 (.value (eb.eval ρ))) = .ok (.bv 32 (sub (.value (ea.eval ρ)) (.value (eb.eval ρ))
          { nuw := nuw, nsw := nsw })) := by simp [evalIntBinaryScalarPure]
    rw [hev]
    by_cases hn : (nuw || nsw) = true
    · obtain ⟨v, hv⟩ := defOk_val hev (hdef (by simpa [needsObl] using hn))
      rw [hv, sub_res hv]; rfl
    · cases nuw <;> cases nsw <;> simp at hn; rfl
  | mul nuw nsw =>
    simp only [absBin, Option.some.injEq] at h; subst h
    have hev : evalIntBinaryScalarPure (.mul nuw nsw) (.bv 32 (.value (ea.eval ρ)))
        (.bv 32 (.value (eb.eval ρ))) = .ok (.bv 32 (mul (.value (ea.eval ρ)) (.value (eb.eval ρ))
          { nuw := nuw, nsw := nsw })) := by simp [evalIntBinaryScalarPure]
    rw [hev]
    by_cases hn : (nuw || nsw) = true
    · obtain ⟨v, hv⟩ := defOk_val hev (hdef (by simpa [needsObl] using hn))
      rw [hv, mul_res hv]; rfl
    · cases nuw <;> cases nsw <;> simp at hn; rfl
  | and => simp [absBin] at h; subst h; rfl
  | or d =>
    simp only [absBin, Option.some.injEq] at h; subst h
    have hev : evalIntBinaryScalarPure (.or d) (.bv 32 (.value (ea.eval ρ)))
        (.bv 32 (.value (eb.eval ρ))) = .ok (.bv 32 (LeanNanoLlvm.Semantics.or
          (.value (ea.eval ρ)) (.value (eb.eval ρ)) { disjoint := d })) := by
      simp [evalIntBinaryScalarPure]
    rw [hev]
    cases d
    · rfl
    · obtain ⟨v, hv⟩ := defOk_val hev (hdef rfl)
      rw [hv, or_res hv]; rfl
  | xor => simp [absBin] at h; subst h; rfl
  | shl nuw nsw =>
    simp only [absBin] at h
    have hev : evalIntBinaryScalarPure (.shl nuw nsw) (.bv 32 (.value (ea.eval ρ)))
        (.bv 32 (.value (eb.eval ρ))) = .ok (.bv 32 (shl (.value (ea.eval ρ)) (.value (eb.eval ρ))
          { nuw := nuw, nsw := nsw })) := by simp [evalIntBinaryScalarPure]
    rw [hev]
    have he := shift_e LExpr.shl LExpr.shlv (fun x k => x <<< k)
      (fun _ _ => rfl) (fun _ _ => rfl) h hbo
    by_cases hn : needsObl (.shl nuw nsw) bo = true
    · obtain ⟨v, hv⟩ := defOk_val hev (hdef hn)
      obtain ⟨hy, rfl⟩ := shl_res hv
      rw [hv, he hy]
    · have hreg : ∀ r, bo ≠ .reg r := by rintro r rfl; simp [needsObl] at hn
      have hy := shift_amt_nf h hbo hreg
      have hf : nuw = false ∧ nsw = false := by
        cases nuw <;> cases nsw <;> cases bo <;> simp_all [needsObl]
      obtain ⟨rfl, rfl⟩ := hf
      rw [shl_nf hy, he hy]
  | lshr ex =>
    simp only [absBin] at h
    have hev : evalIntBinaryScalarPure (.lshr ex) (.bv 32 (.value (ea.eval ρ)))
        (.bv 32 (.value (eb.eval ρ))) = .ok (.bv 32 (lshr (.value (ea.eval ρ)) (.value (eb.eval ρ))
          { exact := ex })) := by simp [evalIntBinaryScalarPure]
    rw [hev]
    have he := shift_e LExpr.lshr LExpr.lshrv (fun x k => x >>> k)
      (fun _ _ => rfl) (fun _ _ => rfl) h hbo
    by_cases hn : needsObl (.lshr ex) bo = true
    · obtain ⟨v, hv⟩ := defOk_val hev (hdef hn)
      obtain ⟨hy, rfl⟩ := lshr_res hv
      rw [hv, he hy]
    · have hreg : ∀ r, bo ≠ .reg r := by rintro r rfl; simp [needsObl] at hn
      have hy := shift_amt_nf h hbo hreg
      have hf : ex = false := by cases ex <;> cases bo <;> simp_all [needsObl]
      subst hf
      rw [lshr_nf hy, he hy]
  | ashr ex =>
    simp only [absBin] at h
    have hev : evalIntBinaryScalarPure (.ashr ex) (.bv 32 (.value (ea.eval ρ)))
        (.bv 32 (.value (eb.eval ρ))) = .ok (.bv 32 (ashr (.value (ea.eval ρ)) (.value (eb.eval ρ))
          { exact := ex })) := by simp [evalIntBinaryScalarPure]
    rw [hev]
    have he := shift_e LExpr.ashr LExpr.ashrv (fun x k => x.sshiftRight k)
      (fun _ _ => rfl) (fun _ _ => rfl) h hbo
    by_cases hn : needsObl (.ashr ex) bo = true
    · obtain ⟨v, hv⟩ := defOk_val hev (hdef hn)
      obtain ⟨hy, rfl⟩ := ashr_res hv
      rw [hv, he hy]
    · have hreg : ∀ r, bo ≠ .reg r := by rintro r rfl; simp [needsObl] at hn
      have hy := shift_amt_nf h hbo hreg
      have hf : ex = false := by cases ex <;> cases bo <;> simp_all [needsObl]
      subst hf
      rw [ashr_nf hy, he hy]
  | udiv _ | sdiv _ | urem | srem => simp [absBin] at h


/-! ## Bytes -/

section Bytes

open RjLLVM.LLVM.Fill (valByte valBytes wrBytes wrBytes_get? wrBytes_size)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

theorem setLogicalBit_le {dl dl' : DataLayout} (h : dl.isLittleEndian = dl'.isLittleEndian) :
    setLogicalBit dl = setLogicalBit dl' := by
  funext bs i v
  unfold setLogicalBit
  rw [h]

theorem writeBitLoop_le {dl dl' : DataLayout} (h : dl.isLittleEndian = dl'.isLittleEndian)
    (off : Nat) (f : Nat → MemBit) :
    ∀ i rem bs, writeBitLoop dl off f i rem bs = writeBitLoop dl' off f i rem bs
  | _, 0, _ => rfl
  | i, rem + 1, bs => by
    simp only [writeBitLoop, setLogicalBit_le h]
    exact writeBitLoop_le h off f (i + 1) rem _

theorem valueToBytes_i32 {dl : DataLayout} (hdl : DlFacts dl) (cfg : SemanticsConfig)
    (v : BitVec 32) : valueToBytes dl cfg (.bv 32 (.value v)) (.int 32) = valBytes v := by
  have hle : dl.isLittleEndian = RjLLVM.LLVM.Add3K.add3Dl.isLittleEndian := by
    simp [DataLayout.isLittleEndian, hdl.le]; rfl
  have h1 : valueToBytes dl cfg (.bv 32 (.value v)) (.int 32) =
      valueToBytes RjLLVM.LLVM.Add3K.add3Dl cfg (.bv 32 (.value v)) (.int 32) := by
    simp only [valueToBytes, writeScalarBits, hdl.bits32, hdl.store32]
    rw [writeBitLoop_le hle]
    rfl
  rw [h1]
  show _ = _
  kernel_rfl

theorem getLogicalBit_valBytes {dl : DataLayout} (hdl : DlFacts dl) (x : BitVec 32) :
    ∀ k, k < 32 → getLogicalBit dl (valBytes x) k = .concrete (x.getLsbD k) none := by
  have : getLogicalBit dl = getLogicalBit RjLLVM.LLVM.Add3K.add3Dl := by
    funext bs i
    simp only [getLogicalBit, getLogicalByte, DataLayout.isLittleEndian, hdl.le]
    rfl
  rw [this]
  exact RjLLVM.LLVM.Add3K.getLogicalBit_valBytes x

/-- Word `l` of a buffer of words. -/
theorem read_bufOf (id : Nat) (B : BitVec 64) (w : Fin 32 → BitVec 32) (l : Nat) (hl : l < 32) :
    MemoryState.readObjectBytes (bufObj id B (bufOf w)) (4 * l) 4 = valBytes (w ⟨l, hl⟩) := by
  simp only [MemoryState.readObjectBytes, bufObj]
  simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
  apply Array.ext
  · simp [valBytes]
  · intro i h1 h2
    simp only [Array.size_ofFn] at h1
    simp only [Array.getElem_ofFn, bufOf, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    have h4 : 4 * l + i < 128 := by omega
    simp only [h4, dite_true, Option.getD_some]
    have hq : (4 * l + i) / 4 = l := by omega
    have hr : (4 * l + i) % 4 = i := by omega
    simp only [hq, hr]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- Word `l` of `w` replaced by `v`. -/
def setW (w : Fin 32 → BitVec 32) (l : Fin 32) (v : BitVec 32) : Fin 32 → BitVec 32 :=
  fun j => if j = l then v else w j

/-- Writing word `l`. -/
theorem wr_bufOf (w : Fin 32 → BitVec 32) (l : Fin 32) (v : BitVec 32) :
    wrBytes (bufOf w) (4 * l.val) (valBytes v) = bufOf (setW w l v) := by
  apply Array.ext_getElem?
  intro n
  rw [wrBytes_get?]
  have hs : (bufOf w).size = 128 := by simp [bufOf]
  have hv : (valBytes v).size = 4 := rfl
  rw [hs, hv]
  simp only [bufOf, Array.getElem?_ofFn]
  by_cases hin : 4 * l.val ≤ n ∧ n < 4 * l.val + 4 ∧ n < 128
  · simp only [hin, and_self, ↓reduceIte]
    have hn : n < 128 := hin.2.2
    have hq : (⟨n / 4, by omega⟩ : Fin 32) = l := by ext; simp; omega
    simp only [dite_true]
    have hw : setW w l v ⟨n / 4, by omega⟩ = v := by rw [hq]; simp [setW]
    have hm : n - 4 * l.val = n % 4 := by omega
    rw [hw, hm, RjLLVM.LLVM.Fill.valBytes_getD _ _ (by omega)]
  · simp only [hin, ↓reduceIte]
    by_cases hn : n < 128
    · have hq : (⟨n / 4, by omega⟩ : Fin 32) ≠ l := by
        intro h; apply hin; have := congrArg Fin.val h; simp at this; omega
      simp only [hn, dite_true, setW, hq, ↓reduceIte]
    · simp only [hn, dite_false]

end Bytes

theorem loadValueChecks_i32 (dl : DataLayout) (mem : MemoryState) (nu : Bool) (x : BitVec 32) :
    loadValueChecks dl mem (.int 32) (.bv 32 (.value x)) false nu [] = .ok (.bv 32 (.value x)) := by
  cases nu <;> rfl

end RjLLVM.Gen.Source
