-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source.Model
import RjLLVM.Gen.Source.Steps

/-!
# The raw buffer intrinsics of a work-item

The step rules of `llvm.amdgcn.raw.ptr.buffer.load.i32` and `.store.i32` (lean-nano-llvm
`amdgpuBufferLoad`/`amdgpuBufferStore`, enabled by `laneCfg`'s `amdgpuBuffers`) through the buffer
resource `rsrcPtr k B` of a parameter, at the byte offset `4 * l + c` (`l` the work-item):

* `rsrc_ofPtr`: the V# `rsrcVal B` decodes to base `B`, `num_records = 128`, stride 0, no swizzle,
  `OOB_SELECT = 0`, type 0;
* `bload_val`: in range (`4 * l + c + 4 ≤ 128`) the load reads word `l + c / 4` of the buffer, else
  it returns `0`;
* `bstore_mem`: in range the store writes that word, else memory is unchanged;
* `exec_bloadL`, `exec_bstoreL`: the interpreter step of the calls.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-! ## The V# -/

theorem rsrc_ofPtr (k : Nat) (B : BitVec 64) (hB : B.toNat < 2 ^ 57) :
    AmdgpuRsrc.ofPtr (rsrcPtr k B) =
      { base := B.toNat, numRecords := 128, rawStride := 0, stride := 0, swizzle := false,
        oobSelect := false, type := 0 } := by
  have hx : (BitVec.ofNat 128 (rsrcVal B.toNat)).toNat = B.toNat + 2 ^ 64 := by
    simp only [rsrcVal, BitVec.toNat_ofNat]
    omega
  simp only [AmdgpuRsrc.ofPtr, rsrcPtr, hx, AmdgpuRsrc.ofNat, AmdgpuRsrc.field,
    Nat.shiftRight_eq_div_pow]
  have h1 : (B.toNat + 2 ^ 64) / 2 ^ 32 % 2 ^ 32 = B.toNat / 2 ^ 32 := by omega
  have h2 : (B.toNat + 2 ^ 64) / 2 ^ 64 % 2 ^ 32 = 1 := by omega
  have h3 : (B.toNat + 2 ^ 64) / 2 ^ 96 % 2 ^ 32 = 0 := by omega
  have h0 : (B.toNat + 2 ^ 64) % 2 ^ 32 = B.toNat % 2 ^ 32 := by omega
  simp only [h0, h1, h2, h3, Nat.zero_div, Nat.zero_mod, Nat.zero_mul]
  have h4 : B.toNat / 2 ^ 32 / 2 ^ 0 % 2 ^ 25 * 2 ^ 32 + B.toNat % 2 ^ 32 = B.toNat := by omega
  have h5 : B.toNat / 2 ^ 32 / 2 ^ 25 % 2 ^ 7 = 0 := by omega
  simp only [h4, h5]
  rfl

/-! ## The access -/

/-- The 64-bit pointer of the in-range access at byte offset `off` (lean-nano-llvm
`amdgpuBufferPtr`) is the pointer to word `off / 4`. -/
theorem bufPtr_eq (k : Nat) (B : BitVec 64) (hB : B.toNat < 2 ^ 57) (off : Nat) (h4 : off % 4 = 0) :
    amdgpuBufferPtr (rsrcPtr k B) (AmdgpuRsrc.ofPtr (rsrcPtr k B)) off = slotP k B (off / 4) := by
  rw [rsrc_ofPtr k B hB]
  simp only [amdgpuBufferPtr, rsrcPtr, slotP]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  omega

/-- The 4-byte access with alignment 1 to word `j` of a buffer. -/
theorem verify_slot1 (mem : MemoryState) (k : Nat) (B : BitVec 64) (bs : Array MemByte) (j : Nat)
    (isStore : Bool) (hget : mem.objects.get? (k + 1) = some (bufObj (k + 1) B bs))
    (hacc : mem.inaccessible = []) (hB : B.toNat + 128 ≤ 2 ^ 64) (hj : j < 32) :
    mem.verifyMemAccess (slotP k B j) 4 1 isStore = .ok (bufObj (k + 1) B bs, 4 * j) := by
  have ha : (B + BitVec.ofNat 64 (4 * j)).toNat = B.toNat + 4 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  have hres : mem.resolveObject? (slotP k B j) = some (bufObj (k + 1) B bs) := hget
  simp only [MemoryState.verifyMemAccess, hres, MemoryState.isInaccessible, hacc]
  simp only [bufObj, slotP, ha]
  cases isStore <;>
    simp [show ¬ (B.toNat + 4 * j < B.toNat) by omega, show ¬ (124 < 4 * j) by omega, Nat.mod_one]

/-- The value a buffer load at byte offset `4 * l + c` reads from the words `W`: word `l + c / 4`
in range, else `0`. -/
def bldVal (W : Fin 32 → BitVec 32) (l c : Nat) : BitVec 32 :=
  if h : 4 * l + c + 4 ≤ 128 then W ⟨l + c / 4, by omega⟩ else 0

theorem bldVal_eval (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (l : Fin 32)
    (k c : Nat) (hc4 : c % 4 = 0) :
    (LExpr.bld k c).eval (laneEnv bufs args l) = bldVal (bufs k) l.val c := by
  simp only [LExpr.eval, laneEnv, bldVal, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : l.val < 2 ^ 32)]
  by_cases h : 4 * l.val + c + 4 ≤ 128
  · simp [h, show l.val + c / 4 < 32 by omega]
  · simp [h]

/-- **The buffer load** through `rsrcPtr k B` at byte offset `vo + so = 4 * l + c` of the
buffer `bufOf W` of parameter `k`. -/
theorem bload_val {dl : DataLayout} (hdl : DlFacts dl) (cfg : SemanticsConfig) (mem : MemoryState)
    (k : Nat) (B : BitVec 64) (hB : B.toNat + 128 ≤ 2 ^ 57) (W : Fin 32 → BitVec 32)
    (hget : mem.objects.get? (k + 1) = some (bufObj (k + 1) B (bufOf W)))
    (hacc : mem.inaccessible = []) (vo so : BitVec 32) (l c : Nat) (hc4 : c % 4 = 0)
    (hv : vo.toNat + so.toNat = 4 * l + c) (o : OracleState) :
    ∃ o', amdgpuBufferLoad dl cfg mem (rsrcPtr k B) vo so o = .ok (.bv 32 (.value (bldVal W l c)), o') := by
  have hB57 : B.toNat < 2 ^ 57 := by omega
  have hR := rsrc_ofPtr k B hB57
  by_cases hr : 4 * l + c + 4 ≤ 128
  · have hr' : vo.toNat + so.toNat + 4 ≤ (AmdgpuRsrc.ofPtr (rsrcPtr k B)).numRecords := by
      rw [hR]; dsimp only; omega
    rw [amdgpuBufferLoad_inRange rfl (by rw [hR]) (by rw [hR]) (by rw [hR]) hr']
    have hp := bufPtr_eq k B hB57 (vo.toNat + so.toNat) (by omega)
    simp only [amdgpuBufferPtr] at hp
    rw [hp, hv, verify_slot1 mem k B (bufOf W) ((4 * l + c) / 4) false hget hacc (by omega)
      (by omega)]
    have hj : (4 * l + c) / 4 < 32 := by omega
    have hrd := read_bufOf (k + 1) B W ((4 * l + c) / 4) hj
    simp only
    rw [hrd]
    obtain ⟨o', ho'⟩ := bytesToValue_int_concrete dl cfg _ 32 (W ⟨(4 * l + c) / 4, hj⟩) o hdl.bits32
      (by decide) (getLogicalBit_valBytes hdl _)
    refine ⟨o', ?_⟩
    rw [ho']
    simp only [bldVal, hr, dite_true]
    have he : (4 * l + c) / 4 = l + c / 4 := by omega
    simp only [he]
  · have hr' : ¬ vo.toNat + so.toNat + 4 ≤ (AmdgpuRsrc.ofPtr (rsrcPtr k B)).numRecords := by
      rw [hR]; dsimp only; omega
    refine ⟨o, ?_⟩
    rw [amdgpuBufferLoad_oob rfl (by rw [hR]) (by rw [hR]) (by rw [hR]) hr']
    simp only [bldVal, hr, dite_false]

/-- **The buffer store** of `x` through `rsrcPtr k B` at byte offset `vo + so = 4 * l`: the
4-byte store into word `l` of the buffer of parameter `k`. -/
theorem bstore_mem {dl : DataLayout} (cfg : SemanticsConfig) (mem : MemoryState)
    (k : Nat) (B : BitVec 64) (hB : B.toNat + 128 ≤ 2 ^ 57) (bs : Array MemByte)
    (hget : mem.objects.get? (k + 1) = some (bufObj (k + 1) B bs))
    (hacc : mem.inaccessible = []) (vo so : BitVec 32) (l : Nat) (hl : l < 32)
    (hv : vo.toNat + so.toNat = 4 * l) (x : RegisterValue) :
    amdgpuBufferStore dl cfg mem x (rsrcPtr k B) vo so =
      .ok (mem.writeObjectBytes (k + 1) (4 * l) (valueToBytes dl cfg x (.int 32))) := by
  have hB57 : B.toNat < 2 ^ 57 := by omega
  have hR := rsrc_ofPtr k B hB57
  have hr' : vo.toNat + so.toNat + 4 ≤ (AmdgpuRsrc.ofPtr (rsrcPtr k B)).numRecords := by
    rw [hR]; dsimp only; omega
  rw [amdgpuBufferStore_inRange rfl (by rw [hR]) (by rw [hR]) (by rw [hR]) hr']
  have hp := bufPtr_eq k B hB57 (vo.toNat + so.toNat) (by omega)
  simp only [amdgpuBufferPtr] at hp
  rw [hp, hv, verify_slot1 mem k B bs ((4 * l) / 4) true hget hacc (by omega) (by omega)]
  have he : 4 * (4 * l / 4) = 4 * l := by omega
  simp only [he, bufObj]

/-! ## The calls -/

theorem reg_exec {dl : DataLayout} {cfg : SemanticsConfig} {regs : AssocMap Identifier RegisterValue}
    {mem : MemoryState} {ty : LlvmType} {r : RawId} {v : RegisterValue} (o : OracleState)
    (h : regs.get? (.local_id r) = some v) :
    execExp dl cfg regs mem ty (.identifier (.local_id r)) o = .ok (v, mem, o) := by
  unfold execExp
  rw [h]

theorem ncf_bload {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId}
    {fmf : FastMathFlags} {r : RawId} {vo so : Opnd} {nr : Bool} {site : CallSiteInfo}
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.bload dst fmf r vo so nr site).enc :: rest)
    (hphi : fr.defn.phisChoiceFree = true) : (Config.running st).nextChoiceFree = true := by
  have h1 : isAllocLibcall (RawId.toString bloadName) = false := by decide
  have h2 : strHasPrefix (RawId.toString bloadName) "llvm.speculative.load" = false := by decide
  cases vo <;> cases so <;>
  simp [Config.nextChoiceFree, hf, hc, SInstr.enc, hphi, Instruction.choiceFreeSyn,
    callArgsChoiceFree, bundlesChoiceFree, freezeChoiceFree, h1, h2, Opnd.exp, Exp.choiceFree]

theorem ncf_bstore {st : MachineState} {fr : CallFrame} {rest : Code} {iid : InstructionId}
    {fmf : FastMathFlags} {v : Opnd} {r : RawId} {vo so : Opnd} {nr : Bool} {site : CallSiteInfo}
    (hf : st.frames = [fr])
    (hc : fr.remainingCode = (SInstr.bstore iid fmf v r vo so nr site).enc :: rest)
    (hphi : fr.defn.phisChoiceFree = true) : (Config.running st).nextChoiceFree = true := by
  have h1 : isAllocLibcall (RawId.toString bstoreName) = false := by decide
  have h2 : strHasPrefix (RawId.toString bstoreName) "llvm.speculative.load" = false := by decide
  cases v <;> cases vo <;> cases so <;>
  simp [Config.nextChoiceFree, hf, hc, SInstr.enc, hphi, Instruction.choiceFreeSyn,
    callArgsChoiceFree, bundlesChoiceFree, freezeChoiceFree, h1, h2, Opnd.exp, Exp.choiceFree]

theorem zero_exec (dl : DataLayout) (cfg : SemanticsConfig) (regs : AssocMap Identifier RegisterValue)
    (mem : MemoryState) (o : OracleState) :
    execExp dl cfg regs mem (.int 32) (.int 0) o = .ok (.bv 32 (.value 0), mem, o) :=
  opnd_exec (a := .imm 0) o rfl

/-- **A buffer load call** `%dst = call i32 @llvm.amdgcn.raw.ptr.buffer.load.i32(ptr addrspace(8)
%r, i32 vo, i32 so, i32 0)` whose load gives `x` (`hld`), in any function tables where the call
is the semantics' intrinsic (`hal`). -/
theorem exec_bloadL {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId}
    {fmf : FastMathFlags} {r : RawId} {vo so : Opnd} {nr : Bool} {site : CallSiteInfo}
    {P : Pointer} {a b x : BitVec 32} (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.bload dst fmf r vo so nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hal : st.allowLibcallsFor bloadName = true)
    (hcfg : st.config.amdgpuBuffers = true)
    (hr : fr.registers.get? (.local_id r) = some (.ptr 8 (.value P)))
    (ha : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) vo.exp =
      some (.ok (.bv 32 (.value a))))
    (hb : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) so.exp =
      some (.ok (.bv 32 (.value b))))
    (hld : ∀ cfg o, ∃ o', amdgpuBufferLoad st.dataLayout cfg st.memory P a b o =
      .ok (.bv 32 (.value x), o')) :
    (execStep o (.running st)).1 = none ∧ (execStep o (.running st)).2.1 = .running
      (st.withFramesAndMemory
        [fr.advance rest (fr.registers.insert (.local_id dst) (.bv 32 (.value x)))
          fr.frameAllocas] st.memory) := by
  obtain ⟨o', ho'⟩ := hld (frameDenormalCfg st fr) o
  have hint := evalNonAllocIntrinsicExec?_amdgpuBufferLoad st.dataLayout (frameDenormalCfg st fr)
    st.memory fmf P a b o true [[], [], [], []]
    (by rw [frameDenormalCfg_amdgpuBuffers, hcfg])
  rw [ho'] at hint
  have hn : RawId.toString bloadName = "llvm.amdgcn.raw.ptr.buffer.load.i32" := rfl
  have hsl := specLoadOracleCall?_amdgpuBufferLoad st st.memory
    [.ptr 8 (.value P), .bv 32 (.value a), .bv 32 (.value b), .bv 32 (.value 0)]
  have hat : ∀ m (ty : LlvmType) v, applyValueAttrsPure st.dataLayout m ty v (byvalDeferredAttrs []) =
      .ok v := fun _ _ _ => rfl
  rcases site with ⟨isTail, cc, fnTy, nw⟩
  cases isTail <;>
  simp only [execStep, hf, hc, SInstr.enc, execInstr, tailHidden, hfa, MemoryState.hide,
    MemoryState.unhide, execCallArgs, reg_exec o hr, opnd_exec o (ha _ _ _),
    opnd_exec o (hb _ _ _), zero_exec, hat,
    execCallee, hn, hal, isAllocLibcall_amdgpuBufferLoad,
    Bool.and_false, Bool.false_eq_true, ite_false, hsl, List.map_cons, List.map_nil, hint, ite_self,
    Except.map, execAssumeBundles, applyRet_bv, finishCallResult] <;> exact ⟨trivial, trivial⟩

/-- **A buffer store call** `call void @llvm.amdgcn.raw.ptr.buffer.store.i32(i32 v,
ptr addrspace(8) %r, i32 vo, i32 so, i32 0)` whose store gives the memory `m'` (`hst`). -/
theorem exec_bstoreL {st : MachineState} {fr : CallFrame} {rest : Code} {iid : InstructionId}
    {fmf : FastMathFlags} {v : Opnd} {r : RawId} {vo so : Opnd} {nr : Bool} {site : CallSiteInfo}
    {P : Pointer} {x a b : BitVec 32} {m' : MemoryState} (o : OracleState)
    (hf : st.frames = [fr])
    (hc : fr.remainingCode = (SInstr.bstore iid fmf v r vo so nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hal : st.allowLibcallsFor bstoreName = true)
    (hcfg : st.config.amdgpuBuffers = true)
    (hr : fr.registers.get? (.local_id r) = some (.ptr 8 (.value P)))
    (hx : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) v.exp =
      some (.ok (.bv 32 (.value x))))
    (ha : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) vo.exp =
      some (.ok (.bv 32 (.value a))))
    (hb : ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32) so.exp =
      some (.ok (.bv 32 (.value b))))
    (hst : ∀ cfg, amdgpuBufferStore st.dataLayout cfg st.memory (.bv 32 (.value x)) P a b = .ok m') :
    (execStep o (.running st)).1 = none ∧ (execStep o (.running st)).2.1 = .running
      (st.withFramesAndMemory [fr.advance rest fr.registers fr.frameAllocas] m') := by
  have hint := evalNonAllocIntrinsicExec?_amdgpuBufferStore st.dataLayout (frameDenormalCfg st fr)
    st.memory fmf (.value x) P a b o true [[], [], [], [], []]
    (by rw [frameDenormalCfg_amdgpuBuffers, hcfg])
  rw [hst] at hint
  have hn : RawId.toString bstoreName = "llvm.amdgcn.raw.ptr.buffer.store.i32" := rfl
  have hsl := specLoadOracleCall?_amdgpuBufferStore st st.memory
    [.bv 32 (.value x), .ptr 8 (.value P), .bv 32 (.value a), .bv 32 (.value b), .bv 32 (.value 0)]
  have hat : ∀ m (ty : LlvmType) v, applyValueAttrsPure st.dataLayout m ty v (byvalDeferredAttrs []) =
      .ok v := fun _ _ _ => rfl
  rcases site with ⟨isTail, cc, fnTy, nw⟩
  cases isTail <;>
  simp only [execStep, hf, hc, SInstr.enc, execInstr, tailHidden, hfa, MemoryState.hide,
    MemoryState.unhide, execCallArgs, reg_exec o hr, opnd_exec o (hx _ _ _), opnd_exec o (ha _ _ _),
    opnd_exec o (hb _ _ _), zero_exec, hat,
    execCallee, hn, hal, isAllocLibcall_amdgpuBufferStore,
    Bool.and_false, Bool.false_eq_true, ite_false, hsl, List.map_cons, List.map_nil, hint, ite_self,
    Except.map, execAssumeBundles, finishCallResult, applyRetFMFAndAttrsPure] <;> exact ⟨trivial, trivial⟩

end RjLLVM.Gen.Source
