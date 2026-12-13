import RjLLVM.LLVM.Run

/-!
# Loads of fully defined integers

A load reads its bytes through `bytesToValue`, which the semantics may resolve by an oracle when
a byte holds `undef` bits. When every bit read is concrete, the oracle plays no part: the
value is the integer the bits spell. This module proves that fact (`bytesToValue_int_concrete`)
and the step rule a deterministic run needs (`detHalts_load`).
-/

namespace RjLLVM.LLVM
open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics

theorem mod_two_pow_succ' (m i : Nat) :
    m % 2 ^ (i + 1) = m % 2 ^ i + (if m.testBit i then 2 ^ i else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have : m / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : m / 2 ^ i % 2 = 1
  · simp [h]
  · have h0 : m / 2 ^ i % 2 = 0 := by omega
    simp [h0]

theorem mod_two_pow_mono (m i : Nat) : m % 2 ^ i ≤ m % 2 ^ (i + 1) := by
  rw [mod_two_pow_succ' m i]; omega

/-- The bit loop of `readScalarBits` over concrete bits without provenance: it adds the bits
`[i, i + rem)` of `m` to `valBits` and leaves the undef, poison and padding flags as they are. -/
theorem readScalarBits.loop_concrete (dl : DataLayout) (cfg : SemanticsConfig)
    (bytes : Array MemByte) (off numBits m : Nat) :
    ∀ (rem i valBits : Nat) (hu ip po : Bool) (pa : Option Provenance) (pn : Bool)
      (o : OracleState),
      (∀ k, k < rem → getLogicalBit dl bytes (off + (i + k)) = .concrete (m.testBit (i + k)) none) →
      i + rem ≤ numBits →
      readScalarBits.loop dl cfg bytes off numBits i rem valBits hu ip po pa pn o =
        (valBits + (m % 2 ^ (i + rem) - m % 2 ^ i), hu, ip, po && rem == 0,
          (if rem = 0 then pa else none), pn, o)
  | 0, i, valBits, hu, ip, po, pa, pn, o, _, _ => by
    simp [readScalarBits.loop]
  | rem + 1, i, valBits, hu, ip, po, pa, pn, o, hb, hn => by
    have h0 := hb 0 (by omega)
    simp only [Nat.add_zero] at h0
    have ih := readScalarBits.loop_concrete dl cfg bytes off numBits m rem (i + 1)
      (valBits + (if m.testBit i then 2 ^ i else 0)) hu ip false none pn o
      (fun k hk => by
        have := hb (k + 1) (by omega)
        rwa [show i + (k + 1) = i + 1 + k by omega] at this) (by omega)
    have hlt : i < numBits := by omega
    have hmono := mod_two_pow_mono m i
    have hsucc := mod_two_pow_succ' m i
    have hmono' : ∀ r, m % 2 ^ (i + 1) ≤ m % 2 ^ (i + 1 + r) := by
      intro r
      induction r with
      | zero => exact Nat.le_refl _
      | succ r ihr => exact Nat.le_trans ihr (mod_two_pow_mono m _)
    have hm2 := hmono' rem
    simp only [readScalarBits.loop, h0, hlt, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    cases hpo : po <;> cases hbit : m.testBit i <;>
      simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, hbit, Nat.add_zero,
        Nat.shiftLeft_eq, Nat.one_mul] at ih ⊢ <;>
      (rw [ih]; simp only [Prod.mk.injEq, Bool.false_and, Bool.true_and]
       refine ⟨?_, ?_⟩
       · rw [show i + 1 + rem = i + (rem + 1) by omega] at hm2 ⊢
         simp only [hbit, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hsucc
         omega
       · simp)

/-- **Reading a fully defined integer.** When each of the `w` bits read is the concrete bit of
`x` (no provenance), `bytesToValue` gives `x`, reports no `undef` bit, and uses no oracle draw
for the value: only the returned oracle depends on `o`. -/
theorem bytesToValue_int_concrete (dl : DataLayout) (cfg : SemanticsConfig) (bytes : Array MemByte)
    (w : Nat) (x : BitVec w) (o : OracleState)
    (hsz : dl.typeSizeInBits (.int w) = w) (halign : DataLayout.alignTo w 8 = w)
    (hb : ∀ k, k < w → getLogicalBit dl bytes k = .concrete (x.getLsbD k) none) :
    ∃ o', bytesToValue dl cfg bytes (.int w) o = (.bv w (.value x), false, o') := by
  have hl : ∀ o', readScalarBits.loop dl cfg bytes 0 w 0 w 0 false false true none false o' =
      (x.toNat, false, false, w == 0, (if w = 0 then none else none), false, o') := by
    intro o'
    rw [readScalarBits.loop_concrete dl cfg bytes 0 w x.toNat w 0 0 false false true none false o'
      (fun k hk => by simpa [BitVec.testBit_toNat] using hb k hk) (by omega)]
    simp [Nat.mod_eq_of_lt x.isLt, Nat.mod_one]
  simp only [bytesToValue]
  unfold readScalarBits
  simp only [hsz, Nat.zero_add, halign, Nat.sub_zero, hl, Bool.false_or, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨_, rfl⟩

/-- Deterministic inversion for a non-volatile `load` from a leaf pointer, when the access is
valid and every resolution of the bytes gives the same value `rv` with no `undef` bit. -/
theorem Step.load_conc_iff {st : MachineState} {frame : CallFrame} {callers : List CallFrame}
    {iid : InstructionId} {ty ptrTy : LlvmType} {ptrExp : Exp} {align? : Option Nat}
    {noundef : Bool} {md : List ValueAttr} {rest : Code} {as : Nat} {p : Pointer}
    {mo : MemoryObject} {off : Nat} {rv val : RegisterValue}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .load ty ptrTy ptrExp align? false noundef md) :: rest)
    (h2 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ptrTy ptrExp =
      some (.ok (.ptr as (.value p))))
    (hver : st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize ty)
      (align?.getD (st.dataLayout.typeABIAlign ty)) false = .ok (mo, off))
    (hbv : ∀ o, ∃ o', bytesToValue st.dataLayout st.config
      (MemoryState.readObjectBytes mo off (st.dataLayout.typeStoreSize ty)) ty o = (rv, false, o'))
    (hchk : loadValueChecks st.dataLayout st.memory ty rv false noundef md = .ok val)
    (ev : Option TraceEvent) (c' : Config) :
    Step (.running st) ev c' ↔
      ev = none ∧
      c' = finishRegInstr st frame callers rest iid val (st.memory.bindWildcard p.prov mo.allocId) := by
  rw [Step.instr_iff hf hc]
  constructor
  · intro hi
    cases hi with
    | load_ok he hv hb hck =>
      have h := (EvalExp.leaf_iff h2 _).mp he; cases h
      rw [hver] at hv; cases hv
      obtain ⟨o, o', hbo⟩ := hb
      obtain ⟨o'', hbo'⟩ := hbv o
      rw [hbo'] at hbo; cases hbo
      rw [hchk] at hck; cases hck
      exact ⟨rfl, rfl⟩
    | load_md_err he hv hb hck =>
      have h := (EvalExp.leaf_iff h2 _).mp he; cases h
      rw [hver] at hv; cases hv
      obtain ⟨o, o', hbo⟩ := hb
      obtain ⟨o'', hbo'⟩ := hbv o
      rw [hbo'] at hbo; cases hbo
      rw [hchk] at hck; cases hck
    | load_ptr_err he => have h := (EvalExp.leaf_iff h2 _).mp he; cases h
    | load_ptr_poison he => have h := (EvalExp.leaf_iff h2 _).mp he; cases h
    | load_ptr_nonptr he hnp =>
      have h := (EvalExp.leaf_iff h2 _).mp he; cases h
      exact False.elim (hnp _ _ rfl)
    | load_mem_err he hv =>
      have h := (EvalExp.leaf_iff h2 _).mp he; cases h
      rw [hver] at hv; cases hv
  · rintro ⟨rfl, rfl⟩
    obtain ⟨o', ho'⟩ := hbv default
    exact StepInstr.load_ok (EvalExp.leaf_ok h2) hver ⟨default, o', ho'⟩ hchk

/-- **A load step** of a fully defined value: the only step from `.running st` is silent and
binds `val` to the instruction's register. -/
theorem detHalts_load {v : RegisterValue} {m : MemoryState} {st : MachineState}
    {frame : CallFrame} {callers : List CallFrame} {iid : InstructionId} {ty ptrTy : LlvmType}
    {ptrExp : Exp} {align? : Option Nat} {noundef : Bool} {md : List ValueAttr} {rest : Code}
    {as : Nat} {p : Pointer} {mo : MemoryObject} {off : Nat} {rv val : RegisterValue}
    (hf : st.frames = frame :: callers)
    (hc : frame.remainingCode = (iid, .load ty ptrTy ptrExp align? false noundef md) :: rest)
    (h2 : evalPureLeafExp? st.dataLayout st.config frame.registers st.memory ptrTy ptrExp =
      some (.ok (.ptr as (.value p))))
    (hver : st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize ty)
      (align?.getD (st.dataLayout.typeABIAlign ty)) false = .ok (mo, off))
    (hbv : ∀ o, ∃ o', bytesToValue st.dataLayout st.config
      (MemoryState.readObjectBytes mo off (st.dataLayout.typeStoreSize ty)) ty o = (rv, false, o'))
    (hchk : loadValueChecks st.dataLayout st.memory ty rv false noundef md = .ok val)
    (hwf : Config.WellFormed (.running st))
    (hrest : Config.WellFormed (finishRegInstr st frame callers rest iid val
        (st.memory.bindWildcard p.prov mo.allocId)) →
      DetHalts v m (finishRegInstr st frame callers rest iid val
        (st.memory.bindWildcard p.prov mo.allocId))) :
    DetHalts v m (.running st) := by
  have hiff := Step.load_conc_iff hf hc h2 hver hbv hchk
  have hs := (hiff none _).2 ⟨rfl, rfl⟩
  exact .step hs (fun ev c'' hs'' => (hiff ev c'').1 hs'') (hrest (Step.preserves_wf hwf hs))

/-! ## Steps that take the state from the goal -/

/-- The state of a running configuration (`default` otherwise). -/
def stOfC : Config → MachineState
  | .running st => st
  | _ => default

/-- The top frame of a state. -/
def topFrame (st : MachineState) (d : CallFrame) : CallFrame := st.frames.headD d

/-- `n` default interpreter steps from `c`. -/
def stepN : Nat → Config → Config
  | 0, c => c
  | n + 1, c => stepN n (execStep default c).2.1

/-- Move to the `.running` form of a configuration the interpreter shows to be running. -/
theorem detHalts_running {v : RegisterValue} {m : MemoryState} {c : Config}
    (hc : c = .running (stOfC c)) (hwf : Config.WellFormed c)
    (k : Config.WellFormed (.running (stOfC c)) → DetHalts v m (.running (stOfC c))) :
    DetHalts v m c := by
  rw [hc]; exact k (hc ▸ hwf)

/-- `detHalts_load` on the top frame `topFrame st d` of a single-frame state. -/
theorem detHalts_load_top {v : RegisterValue} {m : MemoryState} {st : MachineState}
    {d : CallFrame} {iid : InstructionId} {ty ptrTy : LlvmType}
    {ptrExp : Exp} {align? : Option Nat} {noundef : Bool} {md : List ValueAttr}
    {as : Nat} {p : Pointer} {mo : MemoryObject} {off : Nat} {rv val : RegisterValue}
    (hf : st.frames = [topFrame st d])
    (hc : (topFrame st d).remainingCode =
      (iid, .load ty ptrTy ptrExp align? false noundef md) :: (topFrame st d).remainingCode.tail)
    (h2 : evalPureLeafExp? st.dataLayout st.config (topFrame st d).registers st.memory ptrTy ptrExp =
      some (.ok (.ptr as (.value p))))
    (hver : st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize ty)
      (align?.getD (st.dataLayout.typeABIAlign ty)) false = .ok (mo, off))
    (hbv : ∀ o, ∃ o', bytesToValue st.dataLayout st.config
      (MemoryState.readObjectBytes mo off (st.dataLayout.typeStoreSize ty)) ty o = (rv, false, o'))
    (hchk : loadValueChecks st.dataLayout st.memory ty rv false noundef md = .ok val)
    (hwf : Config.WellFormed (.running st))
    (hrest : Config.WellFormed (finishRegInstr st (topFrame st d) [] (topFrame st d).remainingCode.tail
        iid val (st.memory.bindWildcard p.prov mo.allocId)) →
      DetHalts v m (finishRegInstr st (topFrame st d) [] (topFrame st d).remainingCode.tail iid val
        (st.memory.bindWildcard p.prov mo.allocId))) :
    DetHalts v m (.running st) :=
  detHalts_load hf hc h2 hver hbv hchk hwf hrest

/-- `detHalts_store` on the top frame `topFrame st d` of a single-frame state. -/
theorem detHalts_store_top {v : RegisterValue} {m : MemoryState} {st : MachineState}
    {d : CallFrame} {iid : InstructionId}
    {valTy : LlvmType} {valExp : Exp} {ptrTy : LlvmType}
    {ptrExp : Exp} {align? : Option Nat}
    {val : RegisterValue} {as : Nat} {p : Pointer} {mo : MemoryObject} {off : Nat}
    (hf : st.frames = [topFrame st d])
    (hc : (topFrame st d).remainingCode =
      (iid, .store valTy valExp ptrTy ptrExp align? false) :: (topFrame st d).remainingCode.tail)
    (h1 : evalPureLeafExp? st.dataLayout st.config (topFrame st d).registers st.memory valTy valExp =
      some (.ok val))
    (h2 : evalPureLeafExp? st.dataLayout st.config (topFrame st d).registers st.memory ptrTy ptrExp =
      some (.ok (.ptr as (.value p))))
    (hver : st.memory.verifyMemAccess p (st.dataLayout.typeStoreSize valTy)
      (align?.getD (st.dataLayout.typeABIAlign valTy)) true = .ok (mo, off))
    (hwf : Config.WellFormed (.running st))
    (hrest : Config.WellFormed (finishVoidInstr st (topFrame st d) [] (topFrame st d).remainingCode.tail
        ((st.memory.bindWildcard p.prov mo.allocId).writeObjectBytes mo.allocId off
          (valueToBytes st.dataLayout st.config val valTy))) →
      DetHalts v m (finishVoidInstr st (topFrame st d) [] (topFrame st d).remainingCode.tail
        ((st.memory.bindWildcard p.prov mo.allocId).writeObjectBytes mo.allocId off
          (valueToBytes st.dataLayout st.config val valTy)))) :
    DetHalts v m (.running st) :=
  detHalts_store hf hc h1 h2 hver hwf hrest

end RjLLVM.LLVM
