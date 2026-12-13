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

theorem DlFacts.of {dl : DataLayout} (h : dlOk dl = true) : DlFacts dl := by
  simp only [dlOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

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

theorem bin_ok (op : IntBinaryOp) (ea eb e : LExpr) (bo : Opnd) (ρ : Env)
    (h : absBin op ea eb bo = some e)
    (hbo : ∀ k, shiftAmt bo = some k → eb.eval ρ = BitVec.ofNat 32 k) :
    evalIntBinaryScalarPure op (.bv 32 (.value (ea.eval ρ))) (.bv 32 (.value (eb.eval ρ))) =
      .ok (.bv 32 (.value (e.eval ρ))) := by
  cases op with
  | add nuw nsw => cases nuw <;> cases nsw <;> simp [absBin] at h; subst h; rfl
  | sub nuw nsw => cases nuw <;> cases nsw <;> simp [absBin] at h; subst h; rfl
  | mul nuw nsw => cases nuw <;> cases nsw <;> simp [absBin] at h; subst h; rfl
  | and => simp [absBin] at h; subst h; rfl
  | or d => cases d <;> simp [absBin] at h; subst h; rfl
  | xor => simp [absBin] at h; subst h; rfl
  | shl nuw nsw =>
    cases nuw <;> cases nsw <;> simp [absBin] at h
    obtain ⟨k, hk, rfl⟩ := h
    have hk32 := shiftAmt_lt hk
    rw [hbo k hk]
    have hm : k % 4294967296 = k := Nat.mod_eq_of_lt (by omega)
    simp [evalIntBinaryScalarPure, shl, LExpr.eval, bind, Option.bind, hm]
    simp only [show ¬ (32 ≤ k) by omega, ↓reduceIte]
  | lshr ex =>
    cases ex <;> simp [absBin] at h
    obtain ⟨k, hk, rfl⟩ := h
    have hk32 := shiftAmt_lt hk
    rw [hbo k hk]
    have hm : k % 4294967296 = k := Nat.mod_eq_of_lt (by omega)
    simp [evalIntBinaryScalarPure, lshr, LExpr.eval, bind, Option.bind, hm]
    simp only [show ¬ (32 ≤ k) by omega, ↓reduceIte]
  | ashr ex =>
    cases ex <;> simp [absBin] at h
    obtain ⟨k, hk, rfl⟩ := h
    have hk32 := shiftAmt_lt hk
    rw [hbo k hk]
    have hm : k % 4294967296 = k := Nat.mod_eq_of_lt (by omega)
    simp [evalIntBinaryScalarPure, ashr, LExpr.eval, bind, Option.bind, hm, BitVec.sshiftRight']
    simp only [show ¬ (32 ≤ k) by omega, ↓reduceIte]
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
