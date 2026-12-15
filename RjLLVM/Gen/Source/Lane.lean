-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source.BufSteps

/-!
# One work-item, for every analysed definition

`run_detHalts`: from a state whose only frame runs the `SInstr`s `ss` (with registers that agree
with the abstract registers `Γ`, `CtxOk`), the run is the call's only behaviour and ends with the
memory `memAt … (some (sp.out, sp.expr))`, if `absRun Γ stored ss` ends with that store. The proof
is an induction over `ss`; each instruction shape has one step rule (`RjLLVM.Gen.Source.Steps`).

`lane_detHalts`: the call of work-item `l` (`laneCall`) is such a state, by the entry-frame
construction (`entry`).
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)

/-! ## Decoding -/

theorem decodeOpnd_sound : ∀ {e : Exp} {o : Opnd}, decodeOpnd e = some o → o.exp = e := by
  intro e o h
  unfold decodeOpnd at h
  split at h <;> cases h <;> rfl

theorem isWid_eq {f : RawId} (h : isWid f = true) : f = widName := by
  cases f with
  | name s => simp only [isWid] at h; rw [eq_of_strEq h]; rfl
  | anonymous _ => cases h

theorem isAbs_eq {f : RawId} (h : isAbs f = true) : f = absName := by
  cases f with
  | name s => simp only [isAbs] at h; rw [eq_of_strEq h]; rfl
  | anonymous _ => cases h

theorem MM.ofId_sound {f : RawId} {k : MM} (h : MM.ofId f = some k) : f = .name k.name := by
  cases f with
  | name s =>
    simp only [MM.ofId] at h
    split at h
    · cases h; rename_i hs; rw [eq_of_strEq hs]; rfl
    split at h
    · cases h; rename_i hs; rw [eq_of_strEq hs]; rfl
    split at h
    · cases h; rename_i hs; rw [eq_of_strEq hs]; rfl
    split at h
    · cases h; rename_i hs; rw [eq_of_strEq hs]; rfl
    cases h
  | anonymous _ => cases h

theorem decodeArgs_sound :
    ∀ {xs : List (LlvmType × Exp × List ValueAttr)} {os : List Opnd}, decodeArgs xs = some os →
      os.map Opnd.arg = xs
  | [], os, h => by simp only [decodeArgs, Option.some.injEq] at h; subst h; rfl
  | x :: xs, os, h => by
    unfold decodeArgs at h
    split at h
    · rename_i heq; cases heq
    · rename_i e xs' heq
      cases heq
      cases h1 : decodeOpnd e <;> cases h2 : decodeArgs xs <;> simp [h1, h2] at h
      subst h
      simp [Opnd.arg, decodeOpnd_sound h1, decodeArgs_sound h2]
    · cases h

theorem decode_sound {x : InstructionId × Instruction} {s : SInstr} (h : decode x = some s) :
    s.enc = x := by
  unfold decode at h
  split at h
  · split at h <;> cases h; rename_i hw; rw [isWid_eq hw]; rfl
  · split at h
    · rename_i k a' b' h1 h2 h3
      cases h; simp [SInstr.enc, decodeOpnd_sound h2, decodeOpnd_sound h3, MM.ofId_sound h1]
    · cases h
  · split at h
    · rename_i hf
      cases hv' : decodeOpnd _ with
      | none => rw [hv'] at h; cases h
      | some o => rw [hv'] at h; cases h; simp [SInstr.enc, decodeOpnd_sound hv', isAbs_eq hf]
    · cases h
  · split at h <;> cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h
    · rename_i h1 h2
      cases h; simp [SInstr.enc, decodeOpnd_sound h1, decodeOpnd_sound h2]
    · cases h
  · cases hv' : decodeOpnd _ with
    | none => rw [hv'] at h; cases h
    | some o => rw [hv'] at h; cases h; simp [SInstr.enc, decodeOpnd_sound hv']
  · split at h
    · rename_i hfl; cases h; subst hfl; rfl
    · cases h
  · split at h
    · rename_i n os _ h2
      split at h
      · cases h; simp [SInstr.enc, decodeArgs_sound h2]
      · cases h
    · cases h
  · cases h

theorem isBLoad_eq {f : RawId} (h : isBLoad f = true) : f = bloadName := by
  cases f with
  | name s => simp only [isBLoad] at h; rw [eq_of_strEq h]; rfl
  | anonymous _ => cases h

theorem isBStore_eq {f : RawId} (h : isBStore f = true) : f = bstoreName := by
  cases f with
  | name s => simp only [isBStore] at h; rw [eq_of_strEq h]; rfl
  | anonymous _ => cases h

theorem decodeBuf_sound {x : InstructionId × Instruction} {s : SInstr} (h : decodeBuf x = some s) :
    s.enc = x := by
  unfold decodeBuf at h
  split at h
  · split at h
    · rename_i hf
      split at h
      · rename_i vo' so' h1 h2
        cases h; simp [SInstr.enc, decodeOpnd_sound h1, decodeOpnd_sound h2, isBLoad_eq hf]
      · cases h
    · cases h
  · split at h
    · rename_i hf
      split at h
      · rename_i v' vo' so' h1 h2 h3
        cases h
        simp [SInstr.enc, decodeOpnd_sound h1, decodeOpnd_sound h2, decodeOpnd_sound h3,
          isBStore_eq hf]
      · cases h
    · cases h
  · cases h

theorem decodeX_sound {x : InstructionId × Instruction} {s : SInstr} (h : decodeX x = some s) :
    s.enc = x := by
  unfold decodeX at h
  split at h
  · rename_i s' hb; cases h; exact decodeBuf_sound hb
  · exact decode_sound h

theorem decodeAll_sound :
    ∀ {xs : List (InstructionId × Instruction)} {ss : List SInstr}, decodeAll xs = some ss →
      ss.map SInstr.enc = xs
  | [], ss, h => by simp only [decodeAll, Option.some.injEq] at h; subst h; rfl
  | x :: xs, ss, h => by
    simp only [decodeAll] at h
    split at h
    · rename_i s ss' h1 h2
      cases h
      simp [decodeX_sound h1, decodeAll_sound h2]
    · cases h

/-! ## The abstract run -/

theorem absStep_some {Γ : Ctx} {x : Nat × LExpr} {s : SInstr} {Γ' : Ctx} {st' : Stored}
    (h : absStep Γ (some x) s = some (Γ', st')) : st' = some x := by
  cases s with
  | wid => simp only [absStep, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm
  | ext dst op src =>
    simp only [absStep] at h
    split at h
    · cases h; rfl
    · cases h
  | gep dst _ bt p it i =>
    simp only [absStep] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  | load => simp [absStep] at h
  | bin dst op a b =>
    simp only [absStep] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  | store => simp [absStep] at h
  | mm _ _ _ _ _ _ _ | abs _ _ _ _ _ _ | gepc _ _ _ =>
    simp only [absStep] at h
    split at h <;> first | (cases h; rfl) | cases h
  | pf _ _ _ _ _ _ _ =>
    simp only [absStep] at h
    split at h
    · cases h; rfl
    · cases h
  | bload | bstore => simp [absStep] at h

theorem absRun_some : ∀ (ss : List SInstr) (Γ : Ctx) (x : Nat × LExpr) (r : Stored),
    absRun Γ (some x) ss = some r → r = some x
  | [], _, _, _, h => by simp only [absRun, Option.some.injEq] at h; exact h.symm
  | s :: ss, Γ, x, r, h => by
    simp only [absRun] at h
    split at h
    · rename_i Γ' st' hs
      rw [absStep_some hs] at h
      exact absRun_some ss Γ' x r h
    · cases h

/-! ## Concrete registers -/

/-- The value of an abstract register in work-item `l`. -/
def AVal.conc (ρ : Env) (bases : Nat → BitVec 64) (l : Nat) : AVal → RegisterValue
  | .val e => .bv 32 (.value (e.eval ρ))
  | .idx => .bv 64 (.value (BitVec.ofNat 64 l))
  | .ptr k => .ptr 1 (.value (basePtr k (bases k)))
  | .slot k => .ptr 1 (.value (slotP k (bases k) l))
  | .poff k ln c => .ptr 1 (.value (offP k (bases k) ((if ln then BitVec.ofNat 64 (4 * l) else 0) + c)))
  | .rsrc k => .ptr 8 (.value (rsrcPtr k (bases k)))

/-- The pointers of an abstract register name pointer parameters. -/
def AVal.okIn (ps : List Param) : AVal → Prop
  | .ptr k => isPtrAt ps k = true
  | .slot k => isPtrAt ps k = true
  | .poff k _ _ => isPtrAt ps k = true
  | .rsrc k => isRsrcAt ps k = true
  | _ => True

/-- The registers agree with the abstract registers. -/
structure CtxOk (ps : List Param) (ρ : Env) (bases : Nat → BitVec 64) (l : Nat) (Γ : Ctx)
    (regs : AssocMap Identifier RegisterValue) : Prop where
  get : ∀ r a, look Γ r = some a → regs.get? (.local_id r) = some (a.conc ρ bases l)
  ok : ∀ r a, look Γ r = some a → a.okIn ps

theorem CtxOk.nil (ps : List Param) (ρ : Env) (bases : Nat → BitVec 64) (l : Nat)
    (regs : AssocMap Identifier RegisterValue) : CtxOk ps ρ bases l [] regs :=
  ⟨fun _ _ h => by simp [look] at h, fun _ _ h => by simp [look] at h⟩

theorem look_cons (Γ : Ctx) (r r' : RawId) (a : AVal) :
    look ((r, a) :: Γ) r' = if r' = r then some a else look Γ r' := by
  simp only [look, List.lookup]
  by_cases h : r' = r
  · subst h; simp
  · have h' : (r' == r) = false := by simpa using h
    simp [h, h']

theorem CtxOk.cons {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64} {l : Nat} {Γ : Ctx}
    {regs : AssocMap Identifier RegisterValue} (h : CtxOk ps ρ bases l Γ regs) (r : RawId)
    (a : AVal) (ha : a.okIn ps) :
    CtxOk ps ρ bases l ((r, a) :: Γ) (regs.insert (.local_id r) (a.conc ρ bases l)) := by
  constructor
  · intro r' a' h'
    rw [look_cons] at h'
    rw [AssocMap.get?_insert]
    by_cases hr : r' = r
    · subst hr; simp at h' ⊢; exact congrArg _ h'
    · rw [ite_eq_right hr] at h'
      rw [ite_eq_right (by simpa using Ne.symm hr)]
      exact h.get r' a' h'
  · intro r' a' h'
    rw [look_cons] at h'
    by_cases hr : r' = r
    · subst hr; simp at h'; subst h'; exact ha
    · rw [ite_eq_right hr] at h'; exact h.ok r' a' h'

theorem leaf_reg {dl : DataLayout} {cfg : SemanticsConfig} {regs : AssocMap Identifier RegisterValue}
    {mem : MemoryState} {ty : LlvmType} {r : RawId} {v : RegisterValue}
    (h : regs.get? (.local_id r) = some v) :
    evalPureLeafExp? dl cfg regs mem ty (.identifier (.local_id r)) = some (.ok v) := by
  simp [evalPureLeafExp?, h]

theorem absOpnd_leaf {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64} {l : Nat} {Γ : Ctx}
    {regs : AssocMap Identifier RegisterValue} (hΓ : CtxOk ps ρ bases l Γ regs)
    {dl : DataLayout} {cfg : SemanticsConfig} {mem : MemoryState} {o : Opnd} {e : LExpr}
    (h : absOpnd Γ o = some e) :
    evalPureLeafExp? dl cfg regs mem (.int 32) o.exp = some (.ok (.bv 32 (.value (e.eval ρ)))) := by
  cases o with
  | reg r =>
    simp only [absOpnd] at h
    split at h
    · rename_i e' he
      cases h
      exact leaf_reg (hΓ.get r _ he)
    · cases h
  | imm x =>
    simp only [absOpnd, Option.some.injEq] at h
    subst h
    simp only [Opnd.exp, evalPureLeafExp?, LExpr.eval, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The state of a work-item -/

/-- The only frame runs `ss` of `D`; the machine has no other function; the memory is `mem`. -/
structure LaneSt (D : Definition) (dl : DataLayout) (l : Nat) (st : MachineState) (fr : CallFrame)
    (ss : List SInstr) (mem : MemoryState) : Prop where
  frames : st.frames = [fr]
  code : fr.remainingCode = ss.map SInstr.enc
  defn : fr.defn = D
  term : fr.terminator.2 = .retVoid
  allocas : fr.frameAllocas = []
  fns : st.functions = ∅
  decls : st.declarations = ∅
  cfg : st.config = laneCfg l
  dl : st.dataLayout = dl
  mem : st.memory = mem

theorem LaneSt.next {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState} {fr : CallFrame}
    {s : SInstr} {ss : List SInstr} {mem : MemoryState} (h : LaneSt D dl l st fr (s :: ss) mem)
    (regs : AssocMap Identifier RegisterValue) (mem' : MemoryState) :
    LaneSt D dl l (st.withFramesAndMemory [fr.advance (ss.map SInstr.enc) regs fr.frameAllocas] mem')
      (fr.advance (ss.map SInstr.enc) regs fr.frameAllocas) ss mem' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rcases st with ⟨⟩
  rcases fr with ⟨⟩
  exact ⟨rfl, rfl, h3, h4, h5, h6, h7, h8, h9, rfl⟩

theorem LaneSt.step {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState}
    {fr : CallFrame} {s : SInstr} {ss : List SInstr} {mem : MemoryState}
    (h : LaneSt D dl l st fr (s :: ss) mem) (regs : AssocMap Identifier RegisterValue)
    {mem' mem'' : MemoryState} (hm : mem'' = mem') :
    LaneSt D dl l (st.withFramesAndMemory [fr.advance (ss.map SInstr.enc) regs fr.frameAllocas] mem'')
      (fr.advance (ss.map SInstr.enc) regs fr.frameAllocas) ss mem' := by
  subst hm; exact h.next regs mem''

theorem advance_regs (fr : CallFrame) (c : Code) (regs : AssocMap Identifier RegisterValue)
    (a : List AllocId) : (fr.advance c regs a).registers = regs := by
  rcases fr with ⟨⟩; rfl

/-! ## Memory of a work-item -/

/-- The memory of a work-item from the words `w` of `out` (the other buffers hold `bufs`). -/
abbrev memD (sp : EWSpec) (bases : Nat → BitVec 64) (bufs : Nat → Fin 32 → BitVec 32)
    (b : Array MemByte) : MemoryState :=
  memOf sp bases (fun k => if k = sp.out then b else bufOf (bufs k))

/-- The words of `out` before (`none`) and after (`some (_, e)`) the store of work-item `l`. -/
def outAt (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) : Stored → Fin 32 → BitVec 32
  | none => w
  | some (_, e) => setW w l (e.eval (laneEnv bufs args l))

/-- The memory before and after the store of work-item `l`. -/
abbrev memAt (sp : EWSpec) (bases : Nat → BitVec 64) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) (w : Fin 32 → BitVec 32) (l : Fin 32) (stored : Stored) :
    MemoryState :=
  memD sp bases bufs (bufOf (outAt bufs args w l stored))

/-! ## Step rules -/

theorem detHalts_next {v : RegisterValue} {m : MemoryState} {st : MachineState} {c1 : Config}
    (hiff : ∀ ev c', Step (.running st) ev c' ↔ ev = none ∧ c' = c1)
    (hwf : Config.WellFormed (.running st)) (k : Config.WellFormed c1 → DetHalts v m c1) :
    DetHalts v m (.running st) :=
  have hs := (hiff none c1).2 ⟨rfl, rfl⟩
  .step hs (fun ev c'' h => (hiff ev c'').1 h) (k (Step.preserves_wf hwf hs))

theorem exec_gep {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId} {flags : GEPFlags}
    {bt : LlvmType} {p : RawId} {it : LlvmType} {i : RawId} (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.gep dst flags bt p it i).enc :: rest)
    {vp vi r : RegisterValue}
    (hp : fr.registers.get? (.local_id p) = some vp) (hi : fr.registers.get? (.local_id i) = some vi)
    (hg : evalGEPValuesPure st.dataLayout st.memory flags bt (.ptr 1) vp [vi] = .ok r) :
    execStep o (.running st) = (none, finishRegInstr st fr [] rest (.id dst) r st.memory, o) := by
  simp only [execStep, hf, hc, SInstr.enc, execInstr, execExp, hp, execExpList, hi, hg]

theorem ncf_gep {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId} {flags : GEPFlags}
    {bt : LlvmType} {p : RawId} {it : LlvmType} {i : RawId}
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.gep dst flags bt p it i).enc :: rest)
    (hphi : fr.defn.phisChoiceFree = true) : (Config.running st).nextChoiceFree = true := by
  simp [Config.nextChoiceFree, hf, hc, SInstr.enc, hphi, Instruction.choiceFreeSyn,
    Exp.choiceFree, Exp.choiceFreeList, freezeChoiceFree]

theorem ncf_wid {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId}
    {fmf : FastMathFlags} {nr : Bool} {site : CallSiteInfo}
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.wid dst fmf nr site).enc :: rest)
    (hphi : fr.defn.phisChoiceFree = true) : (Config.running st).nextChoiceFree = true := by
  have h1 : isAllocLibcall (RawId.toString widName) = false := by decide
  have h2 : strHasPrefix (RawId.toString widName) "llvm.speculative.load" = false := by decide
  simp [Config.nextChoiceFree, hf, hc, SInstr.enc, hphi, Instruction.choiceFreeSyn,
    callArgsChoiceFree, bundlesChoiceFree, freezeChoiceFree, h1, h2]

theorem ncf_mm {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId} {k : MM}
    {fmf : FastMathFlags} {a b : Opnd} {nr : Bool} {site : CallSiteInfo}
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.mm dst k fmf a b nr site).enc :: rest)
    (hphi : fr.defn.phisChoiceFree = true) : (Config.running st).nextChoiceFree = true := by
  have h1 : isAllocLibcall (RawId.toString (.name k.name)) = false := by cases k <;> decide
  have h2 : strHasPrefix (RawId.toString (.name k.name)) "llvm.speculative.load" = false := by
    cases k <;> decide
  cases a <;> cases b <;>
  simp [Config.nextChoiceFree, hf, hc, SInstr.enc, hphi, Instruction.choiceFreeSyn,
    callArgsChoiceFree, bundlesChoiceFree, freezeChoiceFree, h1, h2, Opnd.exp, Exp.choiceFree]

theorem ncf_abs {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId}
    {fmf : FastMathFlags} {a : Opnd} {p : Bool} {nr : Bool} {site : CallSiteInfo}
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.abs dst fmf a p nr site).enc :: rest)
    (hphi : fr.defn.phisChoiceFree = true) : (Config.running st).nextChoiceFree = true := by
  have h1 : isAllocLibcall (RawId.toString absName) = false := by decide
  have h2 : strHasPrefix (RawId.toString absName) "llvm.speculative.load" = false := by decide
  cases a <;>
  simp [Config.nextChoiceFree, hf, hc, SInstr.enc, hphi, Instruction.choiceFreeSyn,
    callArgsChoiceFree, bundlesChoiceFree, freezeChoiceFree, h1, h2, Opnd.exp, Exp.choiceFree]

theorem bindWildcard_concrete (m : MemoryState) (k a : Nat) :
    m.bindWildcard (.concrete k) a = m := by
  rcases m with ⟨⟩; rfl

theorem gepIdx_cases {it : LlvmType} {a : Option AVal} (h : gepIdxOk it a = true) :
    (it = .int 64 ∧ a = some .idx) ∨ (it = .int 32 ∧ a = some (.val .lane)) := by
  unfold gepIdxOk at h
  split at h
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · cases h

theorem gepTy_size {dl : DataLayout} (hdl : DlFacts dl) {bt : LlvmType} (h : gepTyOk bt = true) :
    dl.typeAllocSize bt = 4 := by
  unfold gepTyOk at h
  split at h
  · exact hdl.allocArr
  · exact hdl.alloc32
  · cases h

theorem shift_eval {Γ : Ctx} {b : Opnd} {eb : LExpr} (hb : absOpnd Γ b = some eb) (ρ : Env) :
    ∀ k, shiftAmt b = some k → eb.eval ρ = BitVec.ofNat 32 k := by
  intro k hk
  cases b with
  | reg r => simp [shiftAmt] at hk
  | imm x =>
    simp only [shiftAmt] at hk
    split at hk
    · rename_i hx
      cases hk
      simp only [absOpnd, Option.some.injEq] at hb
      subst hb
      apply BitVec.eq_of_toNat_eq
      simp only [LExpr.eval, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
      omega
    · cases hk

theorem read_at (sp : EWSpec) (bases : Nat → BitVec 64) (bufs : Nat → Fin 32 → BitVec 32)
    (w : Fin 32 → BitVec 32) (l : Fin 32) (hw : w l = bufs sp.out l) (k : Nat) :
    MemoryState.readObjectBytes
      (bufObj (k + 1) (bases k) (if k = sp.out then bufOf w else bufOf (bufs k))) (4 * l.val) 4 =
      valBytes (bufs k l) := by
  by_cases hk : k = sp.out
  · subst hk; rw [ite_eq_left rfl, read_bufOf _ _ _ _ l.isLt, ← hw]
  · rw [ite_eq_right hk, read_bufOf _ _ _ _ l.isLt]

/-! ## The byte offset `getelementptr` and the prefetch call -/

theorem gepc_ptr {dl : DataLayout} (hdl : DlFacts dl) (mem : MemoryState) (ρ : Env)
    (bases : Nat → BitVec 64) (l k : Nat) (c : Int) :
    evalGEPValuesPure dl mem {} (.int 8) (.ptr 1) ((AVal.ptr k).conc ρ bases l)
      [.bv 64 (.value (BitVec.ofInt 64 c))] =
      .ok ((AVal.poff k false (BitVec.ofInt 64 c)).conc ρ bases l) :=
  gepc_base hdl.idx1 hdl.alloc8 mem k l (bases k) c

theorem gepc_slot {dl : DataLayout} (hdl : DlFacts dl) (mem : MemoryState) (ρ : Env)
    (bases : Nat → BitVec 64) (l k : Nat) (c : Int) :
    evalGEPValuesPure dl mem {} (.int 8) (.ptr 1) ((AVal.slot k).conc ρ bases l)
      [.bv 64 (.value (BitVec.ofInt 64 c))] =
      .ok ((AVal.poff k true (BitVec.ofInt 64 c)).conc ρ bases l) :=
  gepc_slotP hdl.idx1 hdl.alloc8 mem k l (bases k) c

theorem gepc_poff {dl : DataLayout} (hdl : DlFacts dl) (mem : MemoryState) (ρ : Env)
    (bases : Nat → BitVec 64) (l k : Nat) (ln : Bool) (c0 : BitVec 64) (c : Int) :
    evalGEPValuesPure dl mem {} (.int 8) (.ptr 1) ((AVal.poff k ln c0).conc ρ bases l)
      [.bv 64 (.value (BitVec.ofInt 64 c))] =
      .ok ((AVal.poff k ln (c0 + BitVec.ofInt 64 c)).conc ρ bases l) :=
  gepc_offP hdl.idx1 hdl.alloc8 mem k (bases k) _ c0 c

theorem ptrOk_conc {Γ : Ctx} {q : RawId} (h : ptrOk (look Γ q) = true) (ρ : Env)
    (bases : Nat → BitVec 64) (l : Nat) :
    ∃ a Q, look Γ q = some a ∧ a.conc ρ bases l = .ptr 1 (.value Q) := by
  cases hq : look Γ q with
  | none => rw [hq] at h; cases h
  | some a =>
    rw [hq] at h
    cases a with
    | ptr k => exact ⟨_, _, rfl, rfl⟩
    | slot k => exact ⟨_, _, rfl, rfl⟩
    | poff k ln c => exact ⟨_, _, rfl, rfl⟩
    | val _ => cases h
    | idx => cases h
    | rsrc _ => cases h

/-! ## The run of one work-item -/

theorem run_detHalts {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
    {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {w : Fin 32 → BitVec 32}
    {l : Fin 32} (hphi : D.phisChoiceFree = true) (hnr : D.prototype.isNoReturn = false)
    (hret : D.retType? = some .void) (hdl : DlFacts dl) (hB : SrcBases sp bases)
    (hw : w l = bufs sp.out l) :
    ∀ (ss : List SInstr) (Γ : Ctx) (stored : Stored) (st : MachineState) (fr : CallFrame),
      absRun Γ stored ss = some (some (sp.out, sp.expr)) →
      absBldOk sp.out Γ stored ss = true →
      (∀ o ∈ absObl Γ stored ss, o.holds (laneEnv bufs args l) = true) →
      LaneSt D dl l.val st fr ss (memAt sp bases bufs args w l stored) →
      CtxOk sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
      Config.WellFormed (.running st) →
      DetHalts .void (memAt sp bases bufs args w l (some (sp.out, sp.expr))) (.running st)
  | [], Γ, stored, st, fr, hrun, _, _, hS, hΓ, hwf => by
    simp only [absRun, Option.some.injEq] at hrun
    subst hrun
    have hiff := Step.retVoid_top_iff (tid := fr.terminator.1) hS.frames
      (by rw [hS.code]; rfl) (by rw [hS.defn]; exact hret) (by rw [← hS.term])
      (hnr := by rw [hS.defn]; exact hnr)
    refine detHalts_next hiff hwf fun _ => ?_
    rw [hS.allocas, freeAllocaList, hS.mem]
    exact .halted
  | s :: ss, Γ, stored, st, fr, hrun, hbo, hobl, hS, hΓ, hwf => by
    simp only [absRun] at hrun
    cases hs : absStep Γ stored s with
    | none => rw [hs] at hrun; cases hrun
    | some p =>
    obtain ⟨Γ', st'⟩ := p
    rw [hs] at hrun
    have hobl' : (∀ o ∈ oblOf Γ s, o.holds (laneEnv bufs args l) = true) ∧
        ∀ o ∈ absObl Γ' st' ss, o.holds (laneEnv bufs args l) = true := by
      simp only [absObl, hs] at hobl
      exact ⟨obls_of_filter l.isLt rfl (fun o ho => hobl o (List.mem_append_left _ ho)),
        fun o ho => hobl o (List.mem_append_right _ ho)⟩
    have hbo' : ctxBldOk sp.out Γ' = true ∧ absBldOk sp.out Γ' st' ss = true := by
      simp only [absBldOk, hs, Bool.and_eq_true] at hbo
      exact hbo
    have hphi' : fr.defn.phisChoiceFree = true := by rw [hS.defn]; exact hphi
    cases s with
    | wid dst fmf nr site =>
      simp only [absStep, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      refine detHalts_exec (ncf_wid hS.frames hS.code hphi') (fun o => by
        rw [exec_wid o hS.frames hS.code hS.allocas hS.fns hS.decls (by rw [hS.cfg]; rfl)
          (by omega)]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
        (by rw [advance_regs]; exact hΓ.cons dst (.val .lane) trivial) hwf'
    | ext dst op src =>
      simp only [absStep] at hs
      split at hs
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hop, hsrc⟩ := hc
        have hiff := Step.conversionOp_leaf_iff hS.frames hS.code (leaf_reg (hΓ.get src _ hsrc))
          (fun o => conv_ok _ _ _ op hop l.val l.isLt o)
        refine detHalts_next hiff hwf fun hwf' => ?_
        exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
          (by rw [advance_regs]; exact hΓ.cons dst .idx trivial) hwf'
      · cases hs
    | gep dst flags bt p it i =>
      simp only [absStep] at hs
      split at hs
      · rename_i k hp
        split at hs
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          simp only [Bool.and_eq_true] at hc
          obtain ⟨hty, hidx⟩ := hc
          have hk : isPtrAt sp.params k = true := hΓ.ok p _ hp
          have hobj : st.memory.resolveObject? (basePtr k (bases k)) =
              some (bufObj (k + 1) (bases k)
                (if k = sp.out then bufOf (outAt bufs args w l stored) else bufOf (bufs k))) := by
            rw [hS.mem]; exact memOf_get bases _ hk
          have hgep := fun (wd : Nat) (x : BitVec wd) hcan =>
            gep_val st.dataLayout (by rw [hS.dl]; exact hdl.idx1) bt
              (by rw [hS.dl]; exact gepTy_size hdl hty) st.memory flags k (bases k) l.val _ wd x
              hcan l.isLt (hB.fits k hk) hobj rfl rfl
          rcases gepIdx_cases hidx with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
          · refine detHalts_exec (ncf_gep hS.frames hS.code hphi') (fun o => by
              rw [exec_gep o hS.frames hS.code (hΓ.get p _ hp) (hΓ.get i _ hi)
                (hgep 64 _ (can64 flags l.val))]
              exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
            exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
              (by rw [advance_regs]; exact hΓ.cons dst (.slot k) hk) hwf'
          · refine detHalts_exec (ncf_gep hS.frames hS.code hphi') (fun o => by
              rw [exec_gep o hS.frames hS.code (hΓ.get p _ hp) (hΓ.get i _ hi)
                (hgep 32 _ (can32 flags l.val l.isLt))]
              exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
            exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
              (by rw [advance_regs]; exact hΓ.cons dst (.slot k) hk) hwf'
        · cases hs
      · cases hs
    | load dst q nu =>
      simp only [absStep] at hs
      split at hs
      · rename_i k hq
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hk : isPtrAt sp.params k = true := hΓ.ok q _ hq
        have hver := verify_slot st.memory k (bases k)
          (if k = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs k)) l.val false
          (by rw [hS.mem]; exact memOf_get bases _ hk) (by rw [hS.mem]; rfl) (hB.align k hk)
          (hB.fits k hk) l.isLt
        refine detHalts_load (rv := .bv 32 (.value (bufs k l))) hS.frames hS.code
          (leaf_reg (hΓ.get q _ hq)) (by rw [hS.dl, hdl.store32]; exact hver) (fun o => ?_)
          (loadValueChecks_i32 _ _ nu _) hwf fun hwf' => ?_
        · rw [show outAt bufs args w l none = w from rfl, hS.dl, hdl.store32,
            read_at sp bases bufs w l hw k]
          exact bytesToValue_int_concrete _ _ _ 32 _ o hdl.bits32 (by decide)
            (getLogicalBit_valBytes hdl _)
        · exact run_detHalts hphi hnr hret hdl hB hw ss _ none _ _ hrun hbo'.2 hobl'.2
            (hS.step _ (by rw [hS.mem]; exact bindWildcard_concrete _ _ _))
            (by rw [advance_regs]; exact hΓ.cons dst (.val (.buf k)) trivial) hwf'
      · cases hs
    | bin dst op a b =>
      simp only [absStep] at hs
      split at hs
      · rename_i ea eb ha hb
        split at hs
        · rename_i e he
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have hiff := Step.intBinaryOp_leaf_iff hS.frames hS.code (absOpnd_leaf hΓ ha)
            (absOpnd_leaf hΓ hb)
          have hbin := bin_ok op ea eb e b (laneEnv bufs args l) he
            (shift_eval hb (laneEnv bufs args l)) (fun hn => hobl'.1 (.bin op ea eb)
              (by simp [oblOf, ha, hb, hn]))
          have hlift : liftBinaryPure (LlvmType.int 32).scalarType
              (.bv 32 (.value (ea.eval (laneEnv bufs args l))))
              (.bv 32 (.value (eb.eval (laneEnv bufs args l)))) (evalIntBinaryScalarPure op) =
              .ok (.bv 32 (.value (e.eval (laneEnv bufs args l)))) := hbin
          rw [hlift] at hiff
          refine detHalts_next hiff hwf fun hwf' => ?_
          exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
            (by rw [advance_regs]; exact hΓ.cons dst (.val e) trivial) hwf'
        · cases hs
      · cases hs
    | store iid v q =>
      simp only [absStep] at hs
      split at hs
      · rename_i k e hq hv
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hke := absRun_some ss _ (k, e) _ hrun
        simp only [Option.some.injEq, Prod.mk.injEq] at hke
        obtain ⟨rfl, rfl⟩ := hke
        have hk : isPtrAt sp.params sp.out = true := hΓ.ok q _ hq
        have hver := verify_slot st.memory sp.out (bases sp.out)
          (if sp.out = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs sp.out))
          l.val true (by rw [hS.mem]; exact memOf_get bases _ hk) (by rw [hS.mem]; rfl)
          (hB.align _ hk) (hB.fits _ hk) l.isLt
        refine detHalts_store hS.frames hS.code (absOpnd_leaf hΓ hv) (leaf_reg (hΓ.get q _ hq))
          (by rw [hS.dl, hdl.store32]; exact hver) hwf fun hwf' => ?_
        refine run_detHalts hphi hnr hret hdl hB hw ss _ _ _ _ hrun hbo'.2 hobl'.2 (hS.step _ ?_)
          (by rw [advance_regs]; exact hΓ) hwf'
        simp only [slotP, bufObj]
        rw [hS.mem, bindWildcard_concrete, hS.dl, valueToBytes_i32 hdl, memOf_write]
        apply congrArg (memOf sp bases)
        funext j
        by_cases hj : j = sp.out
        · subst hj; simp only [ite_true, outAt]; exact wr_bufOf w l _
        · simp only [hj, ite_false]
      · cases hs
    | mm dst k fmf a b nr site =>
      simp only [absStep] at hs
      split at hs
      · rename_i ea eb ha hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine detHalts_exec (ncf_mm hS.frames hS.code hphi') (fun o => by
          rw [exec_mm o hS.frames hS.code hS.allocas hS.fns hS.decls
            (fun _ _ _ => absOpnd_leaf hΓ ha) (fun _ _ _ => absOpnd_leaf hΓ hb)]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2
          (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst (.val (.ac k.op ea eb)) trivial)
          hwf'
      · cases hs
    | abs dst fmf a p nr site =>
      simp only [absStep] at hs
      split at hs
      · rename_i ea ha
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hx : p = true → ea.eval (laneEnv bufs args l) ≠ BitVec.intMin 32 := by
          intro hp
          have := hobl'.1 (.notMin ea) (by simp [oblOf, ha, hp])
          simpa [Obl.holds] using this
        refine detHalts_exec (ncf_abs hS.frames hS.code hphi') (fun o => by
          rw [exec_abs o hS.frames hS.code hS.allocas hS.fns hS.decls
            (fun _ _ _ => absOpnd_leaf hΓ ha) hx]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2
          (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst (.val (absE ea)) trivial)
          hwf'
      · cases hs
    | gepc dst p c =>
      simp only [absStep] at hs
      have hdl' : DlFacts st.dataLayout := by rw [hS.dl]; exact hdl
      split at hs
      · rename_i k hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine detHalts_exec (ncf_gepc hS.frames hS.code hphi') (fun o => by
          rw [exec_gepc o hS.frames hS.code (hΓ.get p _ hp) (gepc_ptr hdl' _ _ _ _ _ _)]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
          (by rw [advance_regs]; exact hΓ.cons dst _ (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
          hwf'
      · rename_i k hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine detHalts_exec (ncf_gepc hS.frames hS.code hphi') (fun o => by
          rw [exec_gepc o hS.frames hS.code (hΓ.get p _ hp) (gepc_slot hdl' _ _ _ _ _ _)]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
          (by rw [advance_regs]; exact hΓ.cons dst _ (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
          hwf'
      · rename_i k ln c0 hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine detHalts_exec (ncf_gepc hS.frames hS.code hphi') (fun o => by
          rw [exec_gepc o hS.frames hS.code (hΓ.get p _ hp) (gepc_poff hdl' _ _ _ _ _ _ _ _)]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
          (by rw [advance_regs]; exact hΓ.cons dst _ (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
          hwf'
      · cases hs
    | pf iid f fmf q xs nr site =>
      simp only [absStep] at hs
      split at hs
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
        obtain ⟨⟨hn, hq⟩, hx⟩ := hc
        obtain ⟨a, Q, ha, hQ⟩ := ptrOk_conc hq (laneEnv bufs args l) bases l.val
        have hgq := hΓ.get q _ ha
        rw [hQ] at hgq
        let ev : Opnd → BitVec 32 := fun x =>
          match absOpnd Γ x with
          | some e => e.eval (laneEnv bufs args l)
          | none => 0
        have hx' : ∀ x ∈ xs, ∀ dl cfg mem, evalPureLeafExp? dl cfg fr.registers mem (.int 32)
            x.exp = some (.ok (.bv 32 (.value (ev x)))) := by
          intro x hxm dl cfg mem
          cases he : absOpnd Γ x with
          | none => have := hx x hxm; rw [he] at this; cases this
          | some e =>
            have hev : ev x = e.eval (laneEnv bufs args l) := by simp only [ev, he]
            rw [hev]; exact absOpnd_leaf hΓ he
        refine detHalts_exec (ncf_pf hn hS.frames hS.code hphi') (fun o => by
          rw [exec_pf o hS.frames hS.code hS.allocas hS.fns hS.decls hn hgq ev hx']
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHalts hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
          (by rw [advance_regs]; exact hΓ) hwf'
      · cases hs
    | bload dst fmf r vo so nr site =>
      simp only [absStep] at hs
      split at hs
      · rename_i k ev es hr hvo hso
        split at hs
        · rename_i c hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have hk : isRsrcAt sp.params k = true := hΓ.ok r _ hr
          have hkp := isPtrAt_of_rsrc hk
          obtain ⟨d, x, hlo, rfl, hc4, hc128, rfl⟩ := bOff_some hc
          have hvo' := (LExpr.laneOff_eval (ρ := laneEnv bufs args l) hlo l.isLt rfl).1
          have hok : k ≠ sp.out ∨ d + x = 0 := bldOk_head hbo'.1
          have hget : st.memory.objects.get? (k + 1) = some (bufObj (k + 1) (bases k)
              (bufOf (if k = sp.out then outAt bufs args w l none else bufs k))) := by
            rw [hS.mem, memOf_get bases _ hkp, apply_ite bufOf]
          have hW : bldVal (if k = sp.out then outAt bufs args w l none else bufs k) l.val (d + x) =
              bldVal (bufs k) l.val (d + x) := by
            by_cases hko : k = sp.out
            · subst hko
              have h0 : d + x = 0 := by simpa using hok
              simp only [ite_true, outAt, bldVal, h0]
              have : 4 * l.val + 0 + 4 ≤ 128 := by omega
              simp only [this, dite_true, Nat.zero_div, Nat.add_zero]
              exact hw
            · simp only [hko, ite_false]
          refine detHalts_exec (ncf_bload hS.frames hS.code hphi') (fun o =>
            exec_bloadL (x := (LExpr.bld k (d + x)).eval (laneEnv bufs args l)) o hS.frames hS.code
              hS.allocas (by simp [MachineState.allowLibcallsFor, hS.fns, hS.decls])
              (by rw [hS.cfg]; rfl) (hΓ.get r _ hr) (fun _ _ _ => absOpnd_leaf hΓ hvo)
              (fun _ _ _ => absOpnd_leaf hΓ hso) (fun cfg o => by
                rw [bldVal_eval bufs args l k _ hc4, ← hW]
                rw [hS.dl]
                exact bload_val hdl cfg st.memory k (bases k) (hB.rsrc57 k hk) _ hget
                  (by rw [hS.mem]; rfl) (ev.eval (laneEnv bufs args l))
                  ((LExpr.const x).eval (laneEnv bufs args l)) l.val (d + x) hc4
                  (by rw [hvo']; simp only [LExpr.eval, BitVec.toNat_ofNat]; omega) o)) hwf
            fun hwf' => ?_
          exact run_detHalts hphi hnr hret hdl hB hw ss _ none _ _ hrun hbo'.2 hobl'.2
            (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst (.val (.bld k (d + x))) trivial)
            hwf'
        · cases hs
      · cases hs
    | bstore iid fmf v r vo so nr site =>
      simp only [absStep] at hs
      split at hs
      · rename_i k e ev es hr hv hvo hso
        split at hs
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          have hke := absRun_some ss _ (k, e) _ hrun
          simp only [Option.some.injEq, Prod.mk.injEq] at hke
          obtain ⟨rfl, rfl⟩ := hke
          have hk : isRsrcAt sp.params sp.out = true := hΓ.ok r _ hr
          have hkp := isPtrAt_of_rsrc hk
          obtain ⟨d, x, hlo, rfl, hc4, hc128, h0⟩ := bOff_some hc
          have hvo' := (LExpr.laneOff_eval (ρ := laneEnv bufs args l) hlo l.isLt rfl).1
          have hget : st.memory.objects.get? (sp.out + 1) = some (bufObj (sp.out + 1) (bases sp.out)
              (if sp.out = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs sp.out))) := by
            rw [hS.mem]; exact memOf_get bases _ hkp
          refine detHalts_exec (ncf_bstore hS.frames hS.code hphi') (fun o =>
            exec_bstoreL (m' := st.memory.writeObjectBytes (sp.out + 1) (4 * l.val)
              (valBytes (sp.expr.eval (laneEnv bufs args l)))) o hS.frames hS.code hS.allocas
              (by simp [MachineState.allowLibcallsFor, hS.fns, hS.decls])
              (by rw [hS.cfg]; rfl) (hΓ.get r _ hr) (fun _ _ _ => absOpnd_leaf hΓ hv)
              (fun _ _ _ => absOpnd_leaf hΓ hvo) (fun _ _ _ => absOpnd_leaf hΓ hso) (fun cfg => by
                rw [bstore_mem cfg st.memory sp.out (bases sp.out) (hB.rsrc57 _ hk) _ hget
                  (by rw [hS.mem]; rfl) (ev.eval (laneEnv bufs args l))
                  ((LExpr.const x).eval (laneEnv bufs args l)) l.val l.isLt
                  (by rw [hvo']; simp only [LExpr.eval, BitVec.toNat_ofNat]; omega),
                  hS.dl, valueToBytes_i32 hdl])) hwf
            fun hwf' => ?_
          refine run_detHalts hphi hnr hret hdl hB hw ss _ _ _ _ hrun hbo'.2 hobl'.2 (hS.step _ ?_)
            (by rw [advance_regs]; exact hΓ) hwf'
          rw [hS.mem, memOf_write]
          apply congrArg (memOf sp bases)
          funext j
          by_cases hj : j = sp.out
          · subst hj; simp only [ite_true, outAt]; exact wr_bufOf w l _
          · simp only [hj, ite_false]
        · cases hs
      · cases hs

end RjLLVM.Gen.Source
