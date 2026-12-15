-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Source
import RjLLVM.Gen.Source.Access
import RjLLVM.LLVM.CheckedModule
import RjLLVM.Refinement.Behavior
import RjLLVM.Refinement.Refines

/-!
# The projected environment and the full module

`laneCall` (`RjLLVM.Gen.Source.Entry`) runs a work-item with empty function and declaration
tables and a memory with only the buffers, buffer `k` at allocation `k + 1`. `rjdiff`
(`RjLLVMDiff.Source`) runs it in the full module: the function tables of `initModuleExec`, the
module's memory (globals, function objects) with the buffers added at fresh allocation IDs. This
module proves that the two give the same result, and that the full module is defined.

## The environment of a run

* `envAllow fns decls`: the call of `llvm.amdgcn.workitem.id.x` is the semantics' work-item ID,
  and the calls of the intrinsics of `libNames` (`llvm.smin/smax/umin/umax.i32`, `llvm.abs.i32`)
  are the semantics' intrinsics (`MachineState.allowLibcallsFor`): the module does not define the
  names and does not declare them `nobuiltin`. `envOk` (`RjLLVM.CheckedModule`, the check on the module's tables) implies it;
  the empty tables have it.
* `Layout sp bases`: buffer `k` is the object `bufObj (ι k + 1) (bases k) (bytes k)` of the
  memory `M bytes`; a store to `out` changes only the bytes of `out` (`write`); no object is
  inaccessible. `stdLayout` is the memory of `laneCall` (`ι k = k`); `fullLayout` is the
  module's memory `base` with the buffers added at the IDs `ι k + 1` (`FullOk`: injective,
  fresh, below `nextAllocId`; addresses below `nextAddr`).
* `callE fns decls L …`: the call of work-item `l` in that environment. `laneCall` is
  `callE ∅ ∅ (stdLayout …)` (`laneCall_eq`).

## Results

* `lane_detHaltsE`: in every such environment the call of work-item `l` has one behaviour: it
  halts and leaves word `l` of `out` set to `outWords sp bufs args l`. The proof is the one of
  `lane_detHalts`, for any tables and any layout (it covers intrinsic resolution, declarations,
  globals and allocation IDs).
* `projection_refines_full`: the behaviour (`Result` of all runs, observed as the bytes of
  `out`) of the full call and of the projected call are the same, for every input of the
  contract (`Refinement.Equiv`).
* `full_source_defined`: the full module is defined: for every input of the contract every
  work-item (0 to 31) has a run and every run completes normally (`SourceDefined`); the
  return attributes of the intrinsic's declaration (`noundef`, `range(i32 0, hi)`) keep every ID
  0 to 31 (`declRet_id`); every access of the kernel is aligned and in bounds
  (`access_in_bounds`); the 32 work-items in any order end with `out = outWords`
  (`SeqRunE`).
* `access_sound`: an access of `srcAccesses` is the slot of its buffer in the run.
* With obligations (`srcAnalyzeX D dl = some (sp, obls)`): `run_detHaltsEX` takes "every
  obligation of the abstract run holds in `laneEnv bufs args l`" in place of "no obligation";
  `lane_detHaltsEX`, `seqRunE_ofX`, `full_seqRunX`, `callE_resultsX`, `projection_refines_fullX`
  and `full_source_definedX` are the results above on inputs where `OblsHold obls bufs args`.
  The versions without `X` are the instances with `obls = []`.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.LLVM.Projection

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM RjLLVM.Gen
open RjLLVM.Gen.Source
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes laneCfg)
open RjLLVM.LLVM.Add3K (bufOf bufObj)
open RjLLVM.CheckedModule (envOk widDeclOk retAttrOk libOk libNames)
open RjLLVM.Refinement

/-! ## The function tables -/

/-- The calls of the intrinsics of `libNames` are the semantics' intrinsics, and the call of
the work-item intrinsic is the semantics' work-item ID. -/
def envAllow (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration) :
    Bool :=
  libNames.all (libOk fns decls) && libOk fns decls widName

theorem envAllow_of_envOk {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (h : envOk fns decls = true) :
    envAllow fns decls = true := by
  simp only [envOk, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2⟩ := h
  split at h2
  · rename_i d hd
    simp only [widDeclOk, Bool.and_eq_true, Bool.not_eq_true'] at h2
    simp [envAllow, libOk, h0, h1, hd, h2.1.1.1.2]
  · cases h2

theorem envAllow_empty : envAllow ∅ ∅ = true := by
  simp [envAllow, libOk, libNames, AssocMap.get?_empty]

/-! ## Layouts of the buffers -/

/-- **A layout of the buffers.** Buffer `k` (pointer parameter `k`) is the object
`bufObj (ι k + 1) (bases k) (bytes k)` of `M bytes`. -/
structure Layout (sp : EWSpec) (bases : Nat → BitVec 64) where
  ι : Nat → Nat
  M : (Nat → Array MemByte) → MemoryState
  get : ∀ bytes k, isPtrAt sp.params k = true →
    (M bytes).objects.get? (ι k + 1) = some (bufObj (ι k + 1) (bases k) (bytes k))
  write : ∀ bytes off nb, (M bytes).writeObjectBytes (ι sp.out + 1) off nb =
    M (fun k => if k = sp.out then wrBytes (bytes sp.out) off nb else bytes k)
  inacc : ∀ bytes, (M bytes).inaccessible = []

/-- The memory of a work-item from the bytes `b` of `out` (the other buffers hold `bufs`). -/
abbrev memL {sp : EWSpec} {bases : Nat → BitVec 64} (L : Layout sp bases)
    (bufs : Nat → Fin 32 → BitVec 32) (b : Array MemByte) : MemoryState :=
  L.M (fun k => if k = sp.out then b else bufOf (bufs k))

/-- The memory before and after the store of work-item `l`. -/
abbrev memAtL {sp : EWSpec} {bases : Nat → BitVec 64} (L : Layout sp bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) (stored : Stored) : MemoryState :=
  memL L bufs (bufOf (outAt bufs args w l stored))

/-! ## Abstract registers in a layout -/

/-- The value of an abstract register in work-item `l`, buffer `k` at allocation `ι k + 1`. -/
def concI (ι : Nat → Nat) (ρ : Env) (bases : Nat → BitVec 64) (l : Nat) : AVal → RegisterValue
  | .val e => .bv 32 (.value (e.eval ρ))
  | .idx => .bv 64 (.value (BitVec.ofNat 64 l))
  | .ptr k => .ptr 1 (.value (basePtr (ι k) (bases k)))
  | .slot k => .ptr 1 (.value (slotP (ι k) (bases k) l))
  | .poff k ln c =>
    .ptr 1 (.value (offP (ι k) (bases k) ((if ln then BitVec.ofNat 64 (4 * l) else 0) + c)))
  | .rsrc k => .ptr 8 (.value (rsrcPtr (ι k) (bases k)))

/-- The registers agree with the abstract registers. -/
structure CtxOkI (ι : Nat → Nat) (ps : List Param) (ρ : Env) (bases : Nat → BitVec 64) (l : Nat)
    (Γ : Ctx) (regs : AssocMap Identifier RegisterValue) : Prop where
  get : ∀ r a, look Γ r = some a → regs.get? (.local_id r) = some (concI ι ρ bases l a)
  ok : ∀ r a, look Γ r = some a → a.okIn ps

theorem CtxOkI.nil (ι : Nat → Nat) (ps : List Param) (ρ : Env) (bases : Nat → BitVec 64)
    (l : Nat) (regs : AssocMap Identifier RegisterValue) : CtxOkI ι ps ρ bases l [] regs :=
  ⟨fun _ _ h => by simp [look] at h, fun _ _ h => by simp [look] at h⟩

theorem CtxOkI.cons {ι : Nat → Nat} {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64}
    {l : Nat} {Γ : Ctx} {regs : AssocMap Identifier RegisterValue}
    (h : CtxOkI ι ps ρ bases l Γ regs) (r : RawId) (a : AVal) (ha : a.okIn ps) :
    CtxOkI ι ps ρ bases l ((r, a) :: Γ) (regs.insert (.local_id r) (concI ι ρ bases l a)) := by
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

theorem absOpnd_leafI {ι : Nat → Nat} {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64}
    {l : Nat} {Γ : Ctx} {regs : AssocMap Identifier RegisterValue}
    (hΓ : CtxOkI ι ps ρ bases l Γ regs) {dl : DataLayout} {cfg : SemanticsConfig}
    {mem : MemoryState} {o : Opnd} {e : LExpr} (h : absOpnd Γ o = some e) :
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

/-! ## The state of a work-item in an environment -/

/-- The only frame runs `ss` of `D`; the call of the work-item intrinsic is the semantics'
work-item ID; the memory is `mem`. -/
structure LaneE (D : Definition) (dl : DataLayout) (l : Nat) (st : MachineState) (fr : CallFrame)
    (ss : List SInstr) (mem : MemoryState) : Prop where
  frames : st.frames = [fr]
  code : fr.remainingCode = ss.map SInstr.enc
  defn : fr.defn = D
  term : fr.terminator.2 = .retVoid
  allocas : fr.frameAllocas = []
  allow : st.allowLibcallsFor widName = true
  lib : ∀ f ∈ libNames, st.allowLibcallsFor f = true
  cfg : st.config = laneCfg l
  dl : st.dataLayout = dl
  mem : st.memory = mem

theorem LaneE.next {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState}
    {fr : CallFrame} {s : SInstr} {ss : List SInstr} {mem : MemoryState}
    (h : LaneE D dl l st fr (s :: ss) mem) (regs : AssocMap Identifier RegisterValue)
    (mem' : MemoryState) :
    LaneE D dl l (st.withFramesAndMemory [fr.advance (ss.map SInstr.enc) regs fr.frameAllocas] mem')
      (fr.advance (ss.map SInstr.enc) regs fr.frameAllocas) ss mem' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rcases st with ⟨⟩
  rcases fr with ⟨⟩
  exact ⟨rfl, rfl, h3, h4, h5, h6, h7, h8, h9, rfl⟩

theorem LaneE.step {D : Definition} {dl : DataLayout} {l : Nat} {st : MachineState}
    {fr : CallFrame} {s : SInstr} {ss : List SInstr} {mem : MemoryState}
    (h : LaneE D dl l st fr (s :: ss) mem) (regs : AssocMap Identifier RegisterValue)
    {mem' mem'' : MemoryState} (hm : mem'' = mem') :
    LaneE D dl l (st.withFramesAndMemory [fr.advance (ss.map SInstr.enc) regs fr.frameAllocas] mem'')
      (fr.advance (ss.map SInstr.enc) regs fr.frameAllocas) ss mem' := by
  subst hm; exact h.next regs mem''

/-- **The work-item call** in any function tables where the intrinsic is the work-item ID. -/
theorem exec_widE {st : MachineState} {fr : CallFrame} {rest : Code} {dst : RawId}
    {fmf : FastMathFlags} {nr : Bool} {site : CallSiteInfo} {l : Nat} (o : OracleState)
    (hf : st.frames = [fr]) (hc : fr.remainingCode = (SInstr.wid dst fmf nr site).enc :: rest)
    (hfa : fr.frameAllocas = []) (hal : st.allowLibcallsFor widName = true)
    (hw : st.config.workItemId? = some (l, 0, 0)) (hl : l < 1024) :
    execStep o (.running st) = (none, .running (st.withFramesAndMemory
      [fr.advance rest (fr.registers.insert (.local_id dst) (.bv 32 (.value (BitVec.ofNat 32 l))))
        fr.frameAllocas] st.memory), o) := by
  have hint := wi_intr st.dataLayout (frameDenormalCfg st fr) st.memory fmf o true []
    l (by rw [frameDenormalCfg_workItemId, hw]) hl
  have hn : RawId.toString widName = "llvm.amdgcn.workitem.id.x" := rfl
  have hia : isAllocLibcall "llvm.amdgcn.workitem.id.x" = false := by decide
  rcases site with ⟨isTail, cc, fnTy, nw⟩
  cases isTail <;>
  simp only [execStep, hf, hc, SInstr.enc, execInstr, tailHidden, hfa, MemoryState.hide,
    MemoryState.unhide, execCallArgs, execCallee, hn, hal, hia, Bool.and_false, Bool.false_eq_true,
    ite_false, specLoad_wid, List.map_nil, hint, ite_self, execAssumeBundles, applyRet_bv,
    finishCallResult]

theorem read_atI (sp : EWSpec) (bufs : Nat → Fin 32 → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) (hw : w l = bufs sp.out l) (k a : Nat) (B : BitVec 64) :
    MemoryState.readObjectBytes
      (bufObj a B (if k = sp.out then bufOf w else bufOf (bufs k))) (4 * l.val) 4 =
      valBytes (bufs k l) := by
  by_cases hk : k = sp.out
  · subst hk; rw [ite_eq_left rfl, read_bufOf _ _ _ _ l.isLt, ← hw]
  · rw [ite_eq_right hk, read_bufOf _ _ _ _ l.isLt]

/-! ## The run of one work-item, in any environment -/

/-- The run of work-item `l` from instruction list `ss`, if every obligation of the abstract
run holds in the work-item's environment `laneEnv bufs args l`. -/
theorem run_detHaltsEX {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
    (L : Layout sp bases) {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}
    {w : Fin 32 → BitVec 32} {l : Fin 32} (hphi : D.phisChoiceFree = true)
    (hnr : D.prototype.isNoReturn = false) (hret : D.retType? = some .void) (hdl : DlFacts dl)
    (hB : SrcBases sp bases) (hw : w l = bufs sp.out l) :
    ∀ (ss : List SInstr) (Γ : Ctx) (stored : Stored) (st : MachineState) (fr : CallFrame),
      absRun Γ stored ss = some (some (sp.out, sp.expr)) →
      absBldOk sp.out Γ stored ss = true →
      (∀ o ∈ absObl Γ stored ss, o.holds (laneEnv bufs args l) = true) →
      LaneE D dl l.val st fr ss (memAtL L bufs args w l stored) →
      CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
      Config.WellFormed (.running st) →
      DetHalts .void (memAtL L bufs args w l (some (sp.out, sp.expr))) (.running st)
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
        rw [exec_widE o hS.frames hS.code hS.allocas hS.allow (by rw [hS.cfg]; rfl)
          (by omega)]
        exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
      exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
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
        exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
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
          have hobj : st.memory.resolveObject? (basePtr (L.ι k) (bases k)) =
              some (bufObj (L.ι k + 1) (bases k)
                (if k = sp.out then bufOf (outAt bufs args w l stored) else bufOf (bufs k))) := by
            rw [hS.mem]; exact L.get _ k hk
          have hgep := fun (wd : Nat) (x : BitVec wd) hcan =>
            gep_val st.dataLayout (by rw [hS.dl]; exact hdl.idx1) bt
              (by rw [hS.dl]; exact gepTy_size hdl hty) st.memory flags (L.ι k) (bases k) l.val _
              wd x hcan l.isLt (hB.fits k hk) hobj rfl rfl
          rcases gepIdx_cases hidx with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
          · refine detHalts_exec (ncf_gep hS.frames hS.code hphi') (fun o => by
              rw [exec_gep o hS.frames hS.code (hΓ.get p _ hp) (hΓ.get i _ hi)
                (hgep 64 _ (can64 flags l.val))]
              exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
            exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
              (by rw [advance_regs]; exact hΓ.cons dst (.slot k) hk) hwf'
          · refine detHalts_exec (ncf_gep hS.frames hS.code hphi') (fun o => by
              rw [exec_gep o hS.frames hS.code (hΓ.get p _ hp) (hΓ.get i _ hi)
                (hgep 32 _ (can32 flags l.val l.isLt))]
              exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
            exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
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
        have hver := verify_slot st.memory (L.ι k) (bases k)
          (if k = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs k)) l.val false
          (by rw [hS.mem]; exact L.get _ k hk) (by rw [hS.mem]; exact L.inacc _) (hB.align k hk)
          (hB.fits k hk) l.isLt
        refine detHalts_load (rv := .bv 32 (.value (bufs k l))) hS.frames hS.code
          (leaf_reg (hΓ.get q _ hq)) (by rw [hS.dl, hdl.store32]; exact hver) (fun o => ?_)
          (loadValueChecks_i32 _ _ nu _) hwf fun hwf' => ?_
        · rw [show outAt bufs args w l none = w from rfl, hS.dl, hdl.store32,
            read_atI sp bufs w l hw k]
          exact bytesToValue_int_concrete _ _ _ 32 _ o hdl.bits32 (by decide)
            (getLogicalBit_valBytes hdl _)
        · exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ none _ _ hrun hbo'.2 hobl'.2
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
          have hiff := Step.intBinaryOp_leaf_iff hS.frames hS.code (absOpnd_leafI hΓ ha)
            (absOpnd_leafI hΓ hb)
          have hbin := bin_ok op ea eb e b (laneEnv bufs args l) he
            (shift_eval hb (laneEnv bufs args l))
            (fun hn => hobl'.1 (.bin op ea eb) (by simp [oblOf, ha, hb, hn]))
          have hlift : liftBinaryPure (LlvmType.int 32).scalarType
              (.bv 32 (.value (ea.eval (laneEnv bufs args l))))
              (.bv 32 (.value (eb.eval (laneEnv bufs args l)))) (evalIntBinaryScalarPure op) =
              .ok (.bv 32 (.value (e.eval (laneEnv bufs args l)))) := hbin
          rw [hlift] at hiff
          refine detHalts_next hiff hwf fun hwf' => ?_
          exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2 (hS.step _ hS.mem)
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
        have hver := verify_slot st.memory (L.ι sp.out) (bases sp.out)
          (if sp.out = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs sp.out))
          l.val true (by rw [hS.mem]; exact L.get _ _ hk) (by rw [hS.mem]; exact L.inacc _)
          (hB.align _ hk) (hB.fits _ hk) l.isLt
        refine detHalts_store hS.frames hS.code (absOpnd_leafI hΓ hv) (leaf_reg (hΓ.get q _ hq))
          (by rw [hS.dl, hdl.store32]; exact hver) hwf fun hwf' => ?_
        refine run_detHaltsEX L hphi hnr hret hdl hB hw ss _ _ _ _ hrun hbo'.2 hobl'.2 (hS.step _ ?_)
          (by rw [advance_regs]; exact hΓ) hwf'
        simp only [slotP, bufObj]
        rw [hS.mem, bindWildcard_concrete, hS.dl, valueToBytes_i32 hdl, L.write]
        apply congrArg L.M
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
        have hal : st.allowLibcallsFor (.name k.name) = true :=
          hS.lib _ (by cases k <;> simp [libNames, MM.name])
        refine detHalts_exec (ncf_mm hS.frames hS.code hphi') (fun o => by
          rw [exec_mmL o hS.frames hS.code hS.allocas hal
            (fun _ _ _ => absOpnd_leafI hΓ ha) (fun _ _ _ => absOpnd_leafI hΓ hb)]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2
          (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ.cons dst (.val (.ac k.op ea eb)) trivial)
          hwf'
      · cases hs
    | abs dst fmf a p nr site =>
      simp only [absStep] at hs
      split at hs
      · rename_i ea ha
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hal : st.allowLibcallsFor absName = true := hS.lib _ (by simp [libNames])
        have hx : p = true → ea.eval (laneEnv bufs args l) ≠ BitVec.intMin 32 := by
          intro hp
          have := hobl'.1 (.notMin ea) (by simp [oblOf, ha, hp])
          simpa [Obl.holds] using this
        refine detHalts_exec (ncf_abs hS.frames hS.code hphi') (fun o => by
          rw [exec_absL o hS.frames hS.code hS.allocas hal (fun _ _ _ => absOpnd_leafI hΓ ha) hx]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2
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
          rw [exec_gepc o hS.frames hS.code (hΓ.get p _ hp)
            (gepc_base hdl'.idx1 hdl'.alloc8 _ _ l.val _ c)]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2
          (hS.step _ hS.mem) (by
            rw [advance_regs]
            exact hΓ.cons dst (.poff k false _) (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
          hwf'
      · rename_i k hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine detHalts_exec (ncf_gepc hS.frames hS.code hphi') (fun o => by
          rw [exec_gepc o hS.frames hS.code (hΓ.get p _ hp)
            (gepc_slotP hdl'.idx1 hdl'.alloc8 _ _ l.val _ c)]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2
          (hS.step _ hS.mem) (by
            rw [advance_regs]
            exact hΓ.cons dst (.poff k true _) (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
          hwf'
      · rename_i k ln c0 hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine detHalts_exec (ncf_gepc hS.frames hS.code hphi') (fun o => by
          rw [exec_gepc o hS.frames hS.code (hΓ.get p _ hp)
            (gepc_offP hdl'.idx1 hdl'.alloc8 _ _ _ _ _ c)]
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2
          (hS.step _ hS.mem) (by
            rw [advance_regs]
            exact hΓ.cons dst (.poff k ln _) (show isPtrAt sp.params k = true from hΓ.ok p _ hp))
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
        have hal : st.allowLibcallsFor f = true :=
          hS.lib _ (by rcases pfArity_name hn with rfl | rfl | rfl <;> simp [libNames])
        obtain ⟨a, Q, ha, hQ⟩ : ∃ a Q, look Γ q = some a ∧
            concI L.ι (laneEnv bufs args l) bases l.val a = .ptr 1 (.value Q) := by
          cases hq' : look Γ q with
          | none => rw [hq'] at hq; cases hq
          | some a =>
            rw [hq'] at hq
            cases a with
            | ptr k => exact ⟨_, _, rfl, rfl⟩
            | slot k => exact ⟨_, _, rfl, rfl⟩
            | poff k ln c => exact ⟨_, _, rfl, rfl⟩
            | val _ => cases hq
            | idx => cases hq
            | rsrc _ => cases hq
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
            rw [hev]; exact absOpnd_leafI hΓ he
        refine detHalts_exec (ncf_pf hn hS.frames hS.code hphi') (fun o => by
          rw [exec_pfL o hS.frames hS.code hS.allocas hal hn hgq ev hx']
          exact ⟨rfl, rfl⟩) hwf fun hwf' => ?_
        exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ stored _ _ hrun hbo'.2 hobl'.2
          (hS.step _ hS.mem) (by rw [advance_regs]; exact hΓ) hwf'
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
          have hget : st.memory.objects.get? (L.ι k + 1) = some (bufObj (L.ι k + 1) (bases k)
              (bufOf (if k = sp.out then outAt bufs args w l none else bufs k))) := by
            rw [hS.mem, L.get _ _ hkp, apply_ite bufOf]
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
              hS.allocas (hS.lib _ (by simp [libNames]))
              (by rw [hS.cfg]; rfl) (hΓ.get r _ hr) (fun _ _ _ => absOpnd_leafI hΓ hvo)
              (fun _ _ _ => absOpnd_leafI hΓ hso) (fun cfg o => by
                rw [bldVal_eval bufs args l k _ hc4, ← hW]
                rw [hS.dl]
                exact bload_val hdl cfg st.memory (L.ι k) (bases k) (hB.rsrc57 k hk) _ hget
                  (by rw [hS.mem]; exact L.inacc _) (ev.eval (laneEnv bufs args l))
                  ((LExpr.const x).eval (laneEnv bufs args l)) l.val (d + x) hc4
                  (by rw [hvo']; simp only [LExpr.eval, BitVec.toNat_ofNat]; omega) o)) hwf
            fun hwf' => ?_
          exact run_detHaltsEX L hphi hnr hret hdl hB hw ss _ none _ _ hrun hbo'.2 hobl'.2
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
          have hget : st.memory.objects.get? (L.ι sp.out + 1) = some (bufObj (L.ι sp.out + 1)
              (bases sp.out)
              (if sp.out = sp.out then bufOf (outAt bufs args w l none) else bufOf (bufs sp.out))) := by
            rw [hS.mem]; exact L.get _ _ hkp
          refine detHalts_exec (ncf_bstore hS.frames hS.code hphi') (fun o =>
            exec_bstoreL (m' := st.memory.writeObjectBytes (L.ι sp.out + 1) (4 * l.val)
              (valBytes (sp.expr.eval (laneEnv bufs args l)))) o hS.frames hS.code hS.allocas
              (hS.lib _ (by simp [libNames]))
              (by rw [hS.cfg]; rfl) (hΓ.get r _ hr) (fun _ _ _ => absOpnd_leafI hΓ hv)
              (fun _ _ _ => absOpnd_leafI hΓ hvo) (fun _ _ _ => absOpnd_leafI hΓ hso) (fun cfg => by
                rw [bstore_mem cfg st.memory (L.ι sp.out) (bases sp.out) (hB.rsrc57 _ hk) _ hget
                  (by rw [hS.mem]; exact L.inacc _) (ev.eval (laneEnv bufs args l))
                  ((LExpr.const x).eval (laneEnv bufs args l)) l.val l.isLt
                  (by rw [hvo']; simp only [LExpr.eval, BitVec.toNat_ofNat]; omega),
                  hS.dl, valueToBytes_i32 hdl])) hwf
            fun hwf' => ?_
          refine run_detHaltsEX L hphi hnr hret hdl hB hw ss _ _ _ _ hrun hbo'.2 hobl'.2 (hS.step _ ?_)
            (by rw [advance_regs]; exact hΓ) hwf'
          rw [hS.mem, L.write]
          apply congrArg L.M
          funext j
          by_cases hj : j = sp.out
          · subst hj; simp only [ite_true, outAt]; exact wr_bufOf w l _
          · simp only [hj, ite_false]
        · cases hs
      · cases hs

/-- `run_detHaltsEX` without obligations. -/
theorem run_detHaltsE {D : Definition} {dl : DataLayout} {sp : EWSpec} {bases : Nat → BitVec 64}
    (L : Layout sp bases) {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}
    {w : Fin 32 → BitVec 32} {l : Fin 32} (hphi : D.phisChoiceFree = true)
    (hnr : D.prototype.isNoReturn = false) (hret : D.retType? = some .void) (hdl : DlFacts dl)
    (hB : SrcBases sp bases) (hw : w l = bufs sp.out l) :
    ∀ (ss : List SInstr) (Γ : Ctx) (stored : Stored) (st : MachineState) (fr : CallFrame),
      absRun Γ stored ss = some (some (sp.out, sp.expr)) →
      absBldOk sp.out Γ stored ss = true → absObl Γ stored ss = [] →
      LaneE D dl l.val st fr ss (memAtL L bufs args w l stored) →
      CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val Γ fr.registers →
      Config.WellFormed (.running st) →
      DetHalts .void (memAtL L bufs args w l (some (sp.out, sp.expr))) (.running st) :=
  fun ss Γ stored st fr hrun hbo hobl =>
    run_detHaltsEX L hphi hnr hret hdl hB hw ss Γ stored st fr hrun hbo
      (fun o ho => by rw [hobl] at ho; cases ho)

/-! ## The call of a work-item in an environment -/

/-- The argument values of the parameters from parameter `k` on, buffer `j` at allocation
`ι j + 1`. -/
def argValsI (ι : Nat → Nat) (bases : Nat → BitVec 64) (args : Nat → BitVec 32) :
    Nat → List Param → List RegisterValue
  | _, [] => []
  | k, .ptr :: ps => .ptr 1 (.value (basePtr (ι k) (bases k))) :: argValsI ι bases args (k + 1) ps
  | k, .i32 :: ps => .bv 32 (.value (args k)) :: argValsI ι bases args (k + 1) ps
  | k, .rsrc :: ps => .ptr 8 (.value (rsrcPtr (ι k) (bases k))) :: argValsI ι bases args (k + 1) ps

/-- **The call of work-item `l`** with the function tables `fns`, `decls` and the layout `L`,
from the memory whose `out` bytes are `b`. -/
def callE (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
    {sp : EWSpec} {bases : Nat → BitVec 64} (L : Layout sp bases) (D : Definition)
    (dl : DataLayout) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32)
    (b : Array MemByte) (l : Nat) : Config :=
  initCallConfig (laneCfg l) dl (memL L bufs b) fns decls D (argValsI L.ι bases args 0 sp.params)

theorem argValsI_length (ι : Nat → Nat) (bases : Nat → BitVec 64) (args : Nat → BitVec 32) :
    ∀ (k : Nat) (ps : List Param), (argValsI ι bases args k ps).length = ps.length
  | _, [] => rfl
  | k, .ptr :: ps => by simp [argValsI, argValsI_length ι bases args (k + 1) ps]
  | k, .i32 :: ps => by simp [argValsI, argValsI_length ι bases args (k + 1) ps]
  | k, .rsrc :: ps => by simp [argValsI, argValsI_length ι bases args (k + 1) ps]

theorem bind_goI (ι : Nat → Nat) (dl : DataLayout) (mem : MemoryState)
    (attrsL : List (List ValueAttr)) (hattr : attrsL.all (·.all attrOk) = true) (P : List Param)
    (bases : Nat → BitVec 64) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32)
    (l : Fin 32)
    (hfine : ∀ k, isPtrAt P k = true → ArgFine dl mem (.ptr 1 (.value (basePtr (ι k) (bases k)))))
    (h8 : ∀ k, isRsrcAt P k = true → (attrsL.getD k []).all attrOk8 = true) :
    ∀ (tys : List LlvmType) (i : Nat) (nms : List RawId) (acc : AssocMap Identifier RegisterValue)
      (Γ : Ctx), paramsOf tys = some (P.drop i) → nms.length = (P.drop i).length →
      CtxOkI ι P (laneEnv bufs args l) bases l.val Γ acc →
      ∃ regs, bindFrameArgs.go dl mem attrsL [] i tys nms (argValsI ι bases args i (P.drop i))
          acc = .ok regs ∧
        CtxOkI ι P (laneEnv bufs args l) bases l.val (initCtx i nms (P.drop i) Γ) regs
  | [], i, nms, acc, Γ, hps, hlen, hΓ => by
    simp only [paramsOf, Option.some.injEq] at hps
    rw [← hps] at hlen ⊢
    cases nms with
    | nil => exact ⟨acc, by simp [argValsI, bindFrameArgs.go], by simpa [initCtx] using hΓ⟩
    | cons => simp at hlen
  | t :: ts, i, nms, acc, Γ, hps, hlen, hΓ => by
    simp only [paramsOf] at hps
    split at hps
    · rename_i p ps hp hts
      cases hps' : P.drop i with
      | nil => rw [hps'] at hps; cases hps
      | cons p' ps' =>
      rw [hps'] at hps hlen
      simp only [Option.some.injEq, List.cons.injEq] at hps
      obtain ⟨rfl, rfl⟩ := hps
      have hdrop : P.drop (i + 1) = ps := by rw [← List.drop_drop, hps']; rfl
      have hget : P[i]? = some p := by
        have := congrArg (·[0]?) hps'
        simpa [List.getElem?_drop] using this
      cases nms with
      | nil => simp at hlen
      | cons nm nms =>
      have hattrs : (byvalDeferredAttrs (withSiteAttrs (attrsL.getD i [])
          (([] : List (List ValueAttr)).getD i []))).all attrOk = true := by
        apply byvalDeferred_ok
        simp only [List.getD_nil, withSiteAttrs_nil]
        cases hg : attrsL[i]? with
        | none => simp [List.getD, hg]
        | some as =>
          simp only [List.getD, hg, Option.getD_some]
          have := List.all_eq_true.1 hattr as (List.mem_of_getElem? hg)
          simpa using this
      have hlen' : nms.length = ps.length := by simpa using hlen
      cases p with
      | ptr =>
        simp only [paramOf] at hp
        split at hp
        · cases hp
          have hk : isPtrAt P i = true := by simp [isPtrAt, hget, Param.isPtr]
          obtain ⟨regs, h1, h2⟩ := bind_goI ι dl mem attrsL hattr P bases bufs args l hfine h8 ts
            (i + 1) nms
            (acc.insert (.local_id nm) (concI ι (laneEnv bufs args l) bases l.val (AVal.ptr i)))
            ((nm, AVal.ptr i) :: Γ) (by rw [hdrop]; exact hts) (by rw [hdrop]; exact hlen')
            (hΓ.cons nm (.ptr i) hk)
          refine ⟨regs, ?_, ?_⟩
          · rw [hdrop] at h1
            simp only [argValsI, bindFrameArgs.go, RegisterValue.matchesType, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ite_false]
            rw [attrs_id (hfine i hk) _ hattrs]
            exact h1
          · rw [hdrop] at h2; exact h2
        · cases hp
        · cases hp
        · cases hp
      | i32 =>
        simp only [paramOf] at hp
        split at hp
        · cases hp
        · cases hp
          obtain ⟨regs, h1, h2⟩ := bind_goI ι dl mem attrsL hattr P bases bufs args l hfine h8 ts
            (i + 1) nms
            (acc.insert (.local_id nm)
              (concI ι (laneEnv bufs args l) bases l.val (AVal.val (.arg i))))
            ((nm, AVal.val (.arg i)) :: Γ) (by rw [hdrop]; exact hts) (by rw [hdrop]; exact hlen')
            (hΓ.cons nm (.val (.arg i)) trivial)
          refine ⟨regs, ?_, ?_⟩
          · rw [hdrop] at h1
            simp only [argValsI, bindFrameArgs.go, RegisterValue.matchesType, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ite_false]
            rw [attrs_id (v := .bv 32 (.value (args i))) (Or.inl ⟨_, rfl⟩) _ hattrs]
            exact h1
          · rw [hdrop] at h2; exact h2
        · cases hp
        · cases hp
      | rsrc =>
        simp only [paramOf] at hp
        split at hp
        · cases hp
        · cases hp
        · have hk : isRsrcAt P i = true := by simp [isRsrcAt, hget, Param.isRsrc]
          have hattrs8 : (byvalDeferredAttrs (withSiteAttrs (attrsL.getD i [])
              (([] : List (List ValueAttr)).getD i []))).all attrOk8 = true := by
            apply byvalDeferred_ok8
            simp only [List.getD_nil, withSiteAttrs_nil]
            exact h8 i hk
          obtain ⟨regs, h1, h2⟩ := bind_goI ι dl mem attrsL hattr P bases bufs args l hfine h8 ts
            (i + 1) nms
            (acc.insert (.local_id nm) (concI ι (laneEnv bufs args l) bases l.val (AVal.rsrc i)))
            ((nm, AVal.rsrc i) :: Γ) (by rw [hdrop]; exact hts) (by rw [hdrop]; exact hlen')
            (hΓ.cons nm (.rsrc i) hk)
          refine ⟨regs, ?_, ?_⟩
          · rw [hdrop] at h1
            simp only [argValsI, bindFrameArgs.go, RegisterValue.matchesType, beq_self_eq_true,
              Bool.not_true, Bool.false_eq_true, ite_false]
            rw [attrs_id8 _ _ hattrs8]
            exact h1
          · rw [hdrop] at h2; exact h2
        · cases hp
    · cases hps

theorem entryE {D : Definition} {dl : DataLayout} {sp : EWSpec} {argTys : List LlvmType}
    {bid : BlockId} {code : Code} {tid : InstructionId} {ss : List SInstr}
    (hA : Analyzed D dl sp) (hS : Shaped D sp argTys bid code tid ss) {bases : Nat → BitVec 64}
    (L : Layout sp bases) (hB : SrcBases sp bases) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envAllow fns decls = true)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Array MemByte) (l : Fin 32) :
    ∃ st fr, callE fns decls L D dl bufs args b l.val = .running st ∧
      LaneE D dl l.val st fr ss (memL L bufs b) ∧
      CtxOkI L.ι sp.params (laneEnv bufs args l) bases l.val (initCtx 0 D.args sp.params [])
        fr.registers := by
  obtain ⟨hty, hbl, hps, hss, hlen, -, -, hra⟩ := hS
  have h8 : ∀ k, isRsrcAt sp.params k = true →
      (D.prototype.argAttrs.getD k []).all attrOk8 = true := by
    intro k hk
    have := List.all_eq_true.1 hra k (List.mem_range.2 (isRsrcAt_lt hk))
    simpa [hk] using this
  have hfine : ∀ k, isPtrAt sp.params k = true →
      ArgFine dl (memL L bufs b) (.ptr 1 (.value (basePtr (L.ι k) (bases k)))) := by
    intro k hk
    have h0 : (bases k).toNat ≠ 0 := fun h =>
      hB.nonnull k hk (BitVec.eq_of_toNat_eq (by simpa using h))
    refine Or.inr ⟨_, rfl, ?_, hB.align k hk, _, L.get _ k hk, rfl, ?_, rfl, rfl⟩
    · have hn := (DlFacts.of hA.dl).null1
      simp only [DataLayout.getNullPtrValue] at hn
      simp [Pointer.isNull, basePtr, DataLayout.getNullPtrValue, hn, h0]
    · simp [MemoryState.isInaccessible, L.inacc]
  obtain ⟨regs, hgo, hctx⟩ := bind_goI L.ι dl (memL L bufs b) D.prototype.argAttrs hA.attrs
    sp.params bases bufs args l hfine h8 argTys 0 D.args ∅ [] (by simpa using hps)
    (by simpa using hlen) (CtxOkI.nil _ _ _ _ _ _)
  simp only [List.drop_zero] at hgo hctx
  have hlt := paramsOf_length hps
  have hal := argValsI_length L.ι bases args 0 sp.params
  simp only [envAllow, Bool.and_eq_true, List.all_eq_true] at henv
  have hwid : (MachineState.mk [] (memL L bufs b) (laneCfg l.val) dl fns decls {} []).allowLibcallsFor
      widName = true := henv.2
  have hlib : ∀ f ∈ libNames,
      (MachineState.mk [] (memL L bufs b) (laneCfg l.val) dl fns decls {} []).allowLibcallsFor f =
        true := henv.1
  refine ⟨MachineState.mk [⟨D, bid, code, (tid, .retVoid), regs, [], none⟩]
      (memL L bufs b) (laneCfg l.val) dl fns decls {} [],
    ⟨D, bid, code, (tid, .retVoid), regs, [], none⟩, ?_,
    ⟨rfl, ?_, rfl, rfl, rfl, hwid, hlib, rfl, rfl, rfl⟩, hctx⟩
  · simp only [callE, initCallConfig, mkEntryFrameWithMem,
      Definition.atVScale_of_hasScalable_false hA.scal, mkEntryFrame, hty, hbl, bindFrameArgs,
      hlt, hal, hlen, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ite_false, hgo,
      splitPhis_decoded hss, List.isEmpty_nil, Bool.not_true, applyByValCopies]
    rw [ite_eq_right]
    intro hb
    · simp only [List.any_eq_true] at hb
      obtain ⟨as, has, a, ha, hab⟩ := hb
      have := List.all_eq_true.1 (List.all_eq_true.1 hA.attrs as has) a ha
      cases a <;> simp_all [attrOk]
  · exact (decodeAll_sound hss).symm

/-- **One work-item in any environment, with obligations.** For a definition that
`srcAnalyzeX` maps to `(sp, obls)`, tables where the intrinsic is the work-item ID and any
layout of the buffers (well-formed memory), on inputs where every obligation holds
(`OblsHold`), the call of work-item `l` halts and leaves word `l` of `out` set to
`outWords sp bufs args l`. -/
theorem lane_detHaltsEX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (L : Layout sp bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (hobl : OblsHold obls bufs args)
    (w : Fin 32 → BitVec 32) (l : Fin 32) (hw : w l = bufs sp.out l) :
    DetHalts .void (memL L bufs (bufOf (setW w l (outWords sp bufs args l))))
      (callE fns decls L D dl bufs args (bufOf w) l.val) := by
  obtain ⟨hA, argTys, bid, code, tid, ss, hS, hobls⟩ := analyzedX h
  obtain ⟨st, fr, hc, hL, hctx⟩ := entryE hA hS L hB henv bufs args (bufOf w) l
  have hwf : Config.WellFormed (.running st) := by
    show MemoryState.WellFormed st.memory
    rw [hL.mem]
    exact hLwf _
  rw [hc]
  exact run_detHaltsEX L (args := args) hA.phi hA.nr (retType_void hS.1) (DlFacts.of hA.dl) hB hw
    ss _ none st fr hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 (fun o ho => hobl l o (hobls ▸ ho)) hL hctx hwf

/-- **One work-item in any environment.** With tables where the intrinsic is the work-item ID
and any layout of the buffers (well-formed memory), the call of work-item `l` halts and leaves
word `l` of `out` set to `outWords sp bufs args l` (`lane_detHaltsEX` without obligations). -/
theorem lane_detHaltsE {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (L : Layout sp bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (w : Fin 32 → BitVec 32)
    (l : Fin 32) (hw : w l = bufs sp.out l) :
    DetHalts .void (memL L bufs (bufOf (setW w l (outWords sp bufs args l))))
      (callE fns decls L D dl bufs args (bufOf w) l.val) :=
  lane_detHaltsEX (srcAnalyze_X h) hB L hLwf henv bufs args (fun _ _ ho => by cases ho) w l hw

/-! ## The projected environment is an instance -/

/-- The layout of `laneCall`: buffer `k` at allocation `k + 1`, no other object. -/
def stdLayout (sp : EWSpec) (bases : Nat → BitVec 64) : Layout sp bases where
  ι k := k
  M := memOf sp bases
  get bytes _ hk := memOf_get bases bytes hk
  write := memOf_write sp bases
  inacc _ := rfl

theorem argValsI_id (bases : Nat → BitVec 64) (args : Nat → BitVec 32) :
    ∀ (k : Nat) (ps : List Param), argValsI (fun j => j) bases args k ps = argVals bases args k ps
  | _, [] => rfl
  | k, .ptr :: ps => by simp [argValsI, argVals, argValsI_id bases args (k + 1) ps]
  | k, .i32 :: ps => by simp [argValsI, argVals, argValsI_id bases args (k + 1) ps]
  | k, .rsrc :: ps => by simp [argValsI, argVals, argValsI_id bases args (k + 1) ps]

/-- **`laneCall` is the call in the projected environment**: empty tables, `stdLayout`. -/
theorem laneCall_eq (D : Definition) (dl : DataLayout) (sp : EWSpec) (bases : Nat → BitVec 64)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Array MemByte) (l : Nat) :
    laneCall D dl sp bases bufs args b l = callE ∅ ∅ (stdLayout sp bases) D dl bufs args b l := by
  simp only [laneCall, callE, stdLayout, argValsI_id]

/-! ## The full module's memory -/

/-- The buffers `ks` added to the objects `m`, buffer `k` at allocation `ι k + 1`. -/
def addBufs (ι : Nat → Nat) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) :
    List Nat → AssocMap AllocId MemoryObject → AssocMap AllocId MemoryObject
  | [], m => m
  | k :: ks, m => addBufs ι bases bytes ks (m.insert (ι k + 1) (bufObj (ι k + 1) (bases k) (bytes k)))

/-- The pointer parameters other than `out`. -/
def otherBufs (sp : EWSpec) : List Nat :=
  (List.range sp.params.length).filter fun k => isPtrAt sp.params k && k != sp.out

/-- **The memory of the full module**: the module's memory `base` (globals, function objects),
the buffers other than `out` at the IDs `ι k + 1`, then `out`; the next allocation ID `N`, the
next address `A`. -/
def fullMem (base : MemoryState) (sp : EWSpec) (ι : Nat → Nat) (bases : Nat → BitVec 64)
    (N A : Nat) (bytes : Nat → Array MemByte) : MemoryState :=
  { base with
    nextAllocId := N, nextAddr := A,
    objects := (addBufs ι bases bytes (otherBufs sp) base.objects).insert (ι sp.out + 1)
      (bufObj (ι sp.out + 1) (bases sp.out) (bytes sp.out)) }

/-- What the full module's memory needs: a well-formed module memory without inaccessible
objects; fresh, distinct allocation IDs below `N`; addresses below `A`. -/
structure FullOk (sp : EWSpec) (bases : Nat → BitVec 64) (base : MemoryState) (ι : Nat → Nat)
    (N A : Nat) : Prop where
  wf : base.WellFormed
  inacc : base.inaccessible = []
  inj : ∀ j k, isPtrAt sp.params j = true → isPtrAt sp.params k = true → ι j = ι k → j = k
  fresh : ∀ k, isPtrAt sp.params k = true → base.nextAllocId ≤ ι k + 1
  idLt : ∀ k, isPtrAt sp.params k = true → ι k + 1 < N
  nextId : base.nextAllocId ≤ N
  addrLt : ∀ k, isPtrAt sp.params k = true → (bases k).toNat + 128 < A
  nextAddr : base.nextAddr ≤ A

theorem addBufs_get_not (ι : Nat → Nat) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte)
    (id : Nat) : ∀ (ks : List Nat) (m : AssocMap AllocId MemoryObject),
    (∀ j ∈ ks, ι j + 1 ≠ id) → (addBufs ι bases bytes ks m).get? id = m.get? id
  | [], _, _ => rfl
  | k :: ks, m, h => by
    simp only [addBufs]
    rw [addBufs_get_not ι bases bytes id ks _ (fun j hj => h j (List.mem_cons_of_mem _ hj)),
      AssocMap.get?_insert]
    have := h k List.mem_cons_self
    simp [this]

theorem addBufs_get_mem (ι : Nat → Nat) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte)
    (k : Nat) : ∀ (ks : List Nat) (m : AssocMap AllocId MemoryObject), k ∈ ks →
    (∀ j ∈ ks, ι j = ι k → j = k) →
    (addBufs ι bases bytes ks m).get? (ι k + 1) = some (bufObj (ι k + 1) (bases k) (bytes k))
  | [], _, h, _ => by simp at h
  | j :: ks, m, hk, hinj => by
    simp only [addBufs]
    by_cases hks : k ∈ ks
    · exact addBufs_get_mem ι bases bytes k ks _ hks
        (fun j' hj' => hinj j' (List.mem_cons_of_mem _ hj'))
    · have hjk : j = k := by
        rcases List.mem_cons.1 hk with h | h
        · exact h.symm
        · exact absurd h hks
      subst hjk
      rw [addBufs_get_not ι bases bytes _ ks _ (fun j' hj' he => hks (by
        have := hinj j' (List.mem_cons_of_mem _ hj') (by omega)
        subst this; exact hj')), AssocMap.get?_insert]
      simp

theorem addBufs_get_some (ι : Nat → Nat) (bases : Nat → BitVec 64) (bytes : Nat → Array MemByte) :
    ∀ (ks : List Nat) (m : AssocMap AllocId MemoryObject) (id : Nat) (mo : MemoryObject),
    (addBufs ι bases bytes ks m).get? id = some mo →
    m.get? id = some mo ∨ ∃ k ∈ ks, id = ι k + 1 ∧ mo = bufObj (ι k + 1) (bases k) (bytes k)
  | [], _, _, _, h => Or.inl h
  | k :: ks, m, id, mo, h => by
    simp only [addBufs] at h
    rcases addBufs_get_some ι bases bytes ks _ id mo h with h1 | ⟨k', hk', rfl, rfl⟩
    · rw [AssocMap.get?_insert] at h1
      split at h1
      · rename_i heq
        cases h1
        exact Or.inr ⟨k, List.mem_cons_self, (beq_iff_eq.mp heq).symm, rfl⟩
      · exact Or.inl h1
    · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', rfl, rfl⟩

theorem addBufs_congr (ι : Nat → Nat) (bases : Nat → BitVec 64) (b1 b2 : Nat → Array MemByte) :
    ∀ (ks : List Nat) (m : AssocMap AllocId MemoryObject), (∀ k ∈ ks, b1 k = b2 k) →
    addBufs ι bases b1 ks m = addBufs ι bases b2 ks m
  | [], _, _ => rfl
  | k :: ks, m, h => by
    simp only [addBufs, h k List.mem_cons_self]
    exact addBufs_congr ι bases b1 b2 ks _ (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem mem_otherBufs {sp : EWSpec} {k : Nat} :
    k ∈ otherBufs sp ↔ isPtrAt sp.params k = true ∧ k ≠ sp.out := by
  simp only [otherBufs, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨isPtrAt_lt h1, h1, h2⟩

/-- **The layout of the full module.** -/
def fullLayout {sp : EWSpec} {bases : Nat → BitVec 64} {base : MemoryState} {ι : Nat → Nat}
    {N A : Nat} (hF : FullOk sp bases base ι N A) (hout : isPtrAt sp.params sp.out = true) :
    Layout sp bases where
  ι := ι
  M := fullMem base sp ι bases N A
  get bytes k hk := by
    simp only [fullMem, AssocMap.get?_insert]
    by_cases h : k = sp.out
    · subst h; simp
    · have hne : (ι sp.out + 1 == ι k + 1) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, Nat.add_right_cancel_iff]
        intro he; exact h (hF.inj k sp.out hk hout he.symm)
      rw [hne]
      exact addBufs_get_mem ι bases bytes k _ _ (mem_otherBufs.2 ⟨hk, h⟩)
        (fun j hj he => hF.inj j k (mem_otherBufs.1 hj).1 hk he)
  write bytes off nb := by
    have hc : addBufs ι bases bytes (otherBufs sp) base.objects =
        addBufs ι bases (fun k => if k = sp.out then wrBytes (bytes sp.out) off nb else bytes k)
          (otherBufs sp) base.objects :=
      addBufs_congr _ _ _ _ _ _ (fun k hk => by simp [(mem_otherBufs.1 hk).2])
    simp only [fullMem, MemoryState.writeObjectBytes, AssocMap.get?_insert, beq_self_eq_true,
      ↓reduceIte, AssocMap.insert_insert_same, ← hc]
    rfl
  inacc _ := hF.inacc

theorem fullLayout_wf {sp : EWSpec} {bases : Nat → BitVec 64} {base : MemoryState}
    {ι : Nat → Nat} {N A : Nat} (hF : FullOk sp bases base ι N A) (hB : SrcBases sp bases)
    (hout : isPtrAt sp.params sp.out = true) (bytes : Nat → Array MemByte) :
    ((fullLayout hF hout).M bytes).WellFormed where
  nextAllocId_pos := Nat.le_trans hF.wf.nextAllocId_pos hF.nextId
  nextAddr_ge := Nat.le_trans hF.wf.nextAddr_ge hF.nextAddr
  objects_wf := by
    intro id mo h
    have hbuf : ∀ k, isPtrAt sp.params k = true → id = ι k + 1 →
        mo = bufObj (ι k + 1) (bases k) (bytes k) →
        mo.allocId = id ∧ id < N ∧ 1 ≤ mo.baseAddr ∧ mo.baseAddr + max 1 mo.size < A := by
      rintro k hk rfl rfl
      have h0 := hB.nonnull k hk
      have hpos : 1 ≤ (bases k).toNat := by
        rcases Nat.eq_zero_or_pos (bases k).toNat with h' | h'
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h')) h0
        · exact h'
      have := hF.addrLt k hk
      exact ⟨rfl, hF.idLt k hk, hpos, by show (bases k).toNat + max 1 128 < A; omega⟩
    simp only [fullLayout, fullMem, AssocMap.get?_insert] at h
    split at h
    · rename_i heq
      cases h
      exact hbuf sp.out hout (beq_iff_eq.mp heq).symm rfl
    · rcases addBufs_get_some ι bases bytes _ _ id mo h with h1 | ⟨k, hk, h2, h3⟩
      · obtain ⟨a, b, c, d⟩ := hF.wf.objects_wf id mo h1
        exact ⟨a, Nat.lt_of_lt_of_le b hF.nextId, c, Nat.lt_of_lt_of_le d hF.nextAddr⟩
      · exact hbuf k (mem_otherBufs.1 hk).1 h2 h3

/-! ## The allocation IDs of `rjdiff` -/

/-- The allocation IDs `rjdiff` gives the buffers: consecutive from `n0` (the module memory's
`nextAllocId`), in parameter order. `ι k + 1 = n0 + (the number of pointer parameters before
k)`. -/
def rjdiffIds (n0 : Nat) (ps : List Param) (k : Nat) : Nat :=
  n0 - 1 + (ps.take k).countP Param.isPtr

theorem countP_take_lt {ps : List Param} {j k : Nat} (hj : isPtrAt ps j = true) (hjk : j < k) :
    (ps.take j).countP Param.isPtr < (ps.take k).countP Param.isPtr := by
  have hlt := isPtrAt_lt hj
  have hget : ps[j]? = some ps[j] := List.getElem?_eq_getElem hlt
  have hpj : ps[j].isPtr = true := by simpa [isPtrAt, hget] using hj
  have hsplit : ps.take k = ps.take j ++ (ps.take k).drop j := by
    have := List.take_append_drop j (ps.take k)
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjk)] at this
    exact this.symm
  have hl2 : j < (ps.take k).length := by rw [List.length_take]; omega
  have hd : (ps.take k).drop j = ps[j] :: (ps.take k).drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hl2, List.getElem_take]
  rw [hsplit, List.countP_append, hd, List.countP_cons]
  simp [hpj]

theorem rjdiffIds_inj {n0 : Nat} {ps : List Param} {j k : Nat} (hj : isPtrAt ps j = true)
    (hk : isPtrAt ps k = true) (he : rjdiffIds n0 ps j = rjdiffIds n0 ps k) : j = k := by
  simp only [rjdiffIds] at he
  rcases Nat.lt_trichotomy j k with h | h | h
  · have := countP_take_lt hj h; omega
  · exact h
  · have := countP_take_lt hk h; omega

/-- `rjdiff`'s IDs and addresses meet `FullOk`: the next ID after the buffers, the next address
above every buffer. -/
theorem rjdiff_fullOk {sp : EWSpec} {bases : Nat → BitVec 64} {base : MemoryState}
    (hwf : base.WellFormed) (hacc : base.inaccessible = []) (A : Nat)
    (haddr : ∀ k, isPtrAt sp.params k = true → (bases k).toNat + 128 < A)
    (hA : base.nextAddr ≤ A) :
    FullOk sp bases base (rjdiffIds base.nextAllocId sp.params)
      (base.nextAllocId + sp.params.countP Param.isPtr) A := by
  have h1 := hwf.nextAllocId_pos
  refine ⟨hwf, hacc, fun j k hj hk he => rjdiffIds_inj hj hk he, fun k _ => natA _ _ h1,
    fun k hk => ?_, Nat.le_add_right _ _, haddr, hA⟩
  have hlt := isPtrAt_lt hk
  have := countP_take_lt (k := sp.params.length) hk hlt
  rw [List.take_length] at this
  exact natB _ _ _ h1 this
where
  natA (n c : Nat) (h : 1 ≤ n) : n ≤ n - 1 + c + 1 := by omega
  natB (n a b : Nat) (h : 1 ≤ n) (hab : a < b) : n - 1 + a + 1 < n + b := by omega

/-! ## The behaviour of one work-item -/

/-- The input of one work-item's call: the buffer bases, the launch contents, the scalars, the
words of `out` when the work-item starts, and its ID. -/
structure LaneIn where
  bases : Nat → BitVec 64
  bufs : Nat → Fin 32 → BitVec 32
  args : Nat → BitVec 32
  w : Fin 32 → BitVec 32
  l : Fin 32

/-- The contract of a work-item's call: the bases of `SrcBases`; the work-item's word of `out`
is as at the launch (no other work-item writes it). -/
def LaneIn.ok (sp : EWSpec) (i : LaneIn) : Prop := SrcBases sp i.bases ∧ i.w i.l = i.bufs sp.out i.l

/-- A halted configuration. -/
def isHalted : Config → Prop
  | .halted _ _ => True
  | _ => False

/-- A `DetHalts` configuration is a `DetPath` to `.halted v m` for `llvmRel` with the final
predicate `isHalted` (the adapter `llvm_detPath_of_detHalts` with a coarser final predicate). -/
theorem detPath_isHalted {v : RegisterValue} {m : MemoryState} {c : Config}
    (h : DetHalts v m c) : ∃ n, DetPath llvmRel isHalted (.halted v m) n c := by
  induction h with
  | halted => exact ⟨0, rfl, trivial, fun _ ⟨_, hs⟩ => DetHalts.not_step_halted hs⟩
  | @step c c' hs huniq _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_, c', ⟨none, hs⟩, fun t ⟨ev, ht⟩ => (huniq ev t ht).2, hn⟩
    intro hc
    cases c with
    | halted => exact DetHalts.not_step_halted hs
    | _ => exact hc

/-- The observation of a configuration: the bytes of `out` (allocation `ι out + 1`). -/
def outObs {sp : EWSpec} {bases : Nat → BitVec 64} (L : Layout sp bases) : Config →
    Option (Array MemByte)
  | .halted _ m => (m.objects.get? (L.ι sp.out + 1)).map (·.bytes)
  | _ => none

/-- **The behaviour of the full module** for the tables `fns`, `decls` and the layouts `Lf`: the
results of all runs of the call (`llvmRel`), observed as the bytes of `out`. -/
def fullBeh (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
    (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (Lf : (bases : Nat → BitVec 64) → Layout sp bases) : Beh LaneIn (Result (Option (Array MemByte))) :=
  fun i r => runResult llvmRel isHalted (outObs (Lf i.bases))
    (callE fns decls (Lf i.bases) D dl i.bufs i.args (bufOf i.w) i.l.val) r

/-- **The behaviour of the projected call** `laneCall`. -/
def projBeh (D : Definition) (dl : DataLayout) (sp : EWSpec) :
    Beh LaneIn (Result (Option (Array MemByte))) :=
  fun i r => runResult llvmRel isHalted (outObs (stdLayout sp i.bases))
    (laneCall D dl sp i.bases i.bufs i.args (bufOf i.w) i.l.val) r

/-- The bytes of `out` after the work-item. -/
def laneOut (sp : EWSpec) (i : LaneIn) : Array MemByte :=
  bufOf (setW i.w i.l (outWords sp i.bufs i.args i.l))

theorem outObs_memL {sp : EWSpec} {bases : Nat → BitVec 64} (L : Layout sp bases)
    (hout : isPtrAt sp.params sp.out = true) (v : RegisterValue) (bufs : Nat → Fin 32 → BitVec 32)
    (b : Array MemByte) : outObs L (.halted v (memL L bufs b)) = some b := by
  simp only [outObs, memL, L.get _ _ hout, Option.map_some, bufObj, ite_true]

/-- In any environment, the results of the call are exactly `done (some (laneOut sp i))`. -/
theorem callE_results {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) {i : LaneIn} (hi : i.ok sp) (L : Layout sp i.bases)
    (hLwf : ∀ bytes, (L.M bytes).WellFormed) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envAllow fns decls = true)
    (r : Result (Option (Array MemByte))) :
    runResult llvmRel isHalted (outObs L) (callE fns decls L D dl i.bufs i.args (bufOf i.w) i.l.val) r
      ↔ r = .done (some (laneOut sp i)) := by
  have hd := lane_detHaltsE h hi.1 L hLwf henv i.bufs i.args i.w i.l hi.2
  obtain ⟨n, hp'⟩ := detPath_isHalted hd
  have hout : isPtrAt sp.params sp.out = true := by
    have := (analyzed h).1.wf
    simp only [EWSpec.wf, Bool.and_eq_true] at this
    exact this.1
  rw [hp'.runResult_iff, outObs_memL L hout]
  exact Iff.rfl

/-- **Projection theorem.** For an analysed kernel, tables of the full module where the
intrinsic is the work-item ID, and the full module's layouts `Lf` (well-formed memory): on every
input of the contract the full call and the projected call `laneCall` have the same results
(each refines the other). -/
theorem projection_refines_full {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envOk fns decls = true)
    (Lf : (bases : Nat → BitVec 64) → Layout sp bases)
    (hLwf : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    Equiv (LaneIn.ok sp) (fullBeh fns decls D dl sp Lf) (projBeh D dl sp) := by
  have hout : isPtrAt sp.params sp.out = true := by
    have := (analyzed h).1.wf
    simp only [EWSpec.wf, Bool.and_eq_true] at this
    exact this.1
  have key : ∀ i, i.ok sp → ∀ r, fullBeh fns decls D dl sp Lf i r ↔ projBeh D dl sp i r := by
    intro i hi r
    simp only [fullBeh, projBeh, laneCall_eq]
    rw [callE_results h hi _ (hLwf _ hi.1) (envAllow_of_envOk henv),
      callE_results h hi _ (memOf_wf hi.1 hout) envAllow_empty]
  exact ⟨fun i hi o ho => (key i hi o).2 ho, fun i hi o ho => (key i hi o).1 ho⟩

/-! ## Definedness of the full module -/

theorem retAttr_single {dl : DataLayout} {mem : MemoryState} (l : Nat) (hl : l < 32)
    {a : ValueAttr} (ha : retAttrOk a = true) :
    applySingleAttrPure dl mem (.int 32) (.bv 32 (.value (BitVec.ofNat 32 l))) a =
      .ok (.bv 32 (.value (BitVec.ofNat 32 l))) := by
  cases a with
  | noundef => simp [applySingleAttrPure, RegisterValue.containsPoison]
  | range lo hi =>
    simp only [retAttrOk, decide_eq_true_eq] at ha
    obtain ⟨rfl, h1, h2⟩ := ha
    have hhi : (BitVec.ofInt 32 hi).toNat = hi.toNat := by
      rw [BitVec.toNat_ofInt]; omega
    have hl' : (BitVec.ofNat 32 l).toNat = l := by rw [BitVec.toNat_ofNat]; omega
    simp [applySingleAttrPure, liftUnaryPure, LlvmType.scalarType, hhi, hl']
    omega
  | _ => simp [retAttrOk] at ha

theorem retAttrsSeq_id {dl : DataLayout} {mem : MemoryState} (l : Nat) (hl : l < 32) :
    ∀ attrs : List ValueAttr, (∀ a ∈ attrs, retAttrOk a = true) →
      applyValueAttrsSeq dl mem (.int 32) (.bv 32 (.value (BitVec.ofNat 32 l))) attrs =
        .ok (.bv 32 (.value (BitVec.ofNat 32 l)))
  | [], _ => rfl
  | a :: as, h => by
    simp only [applyValueAttrsSeq, retAttr_single l hl (h a List.mem_cons_self)]
    exact retAttrsSeq_id l hl as (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- **The declaration's return attributes keep every work-item ID** of the launch: for a
declaration that `widDeclOk` accepts (`noundef`, `range(i32 0, hi)` with `32 ≤ hi`), applying
its return attributes to the ID `l < 32` gives `l`. So LLVM's reading of the call (which
applies the declaration's return attributes, and makes the result poison outside the range) is
the semantics' value. -/
theorem declRet_id {d : Declaration} (hd : widDeclOk d = true) {dl : DataLayout}
    {mem : MemoryState} (l : Nat) (hl : l < 32) :
    applyValueAttrsPure dl mem (.int 32) (.bv 32 (.value (BitVec.ofNat 32 l))) d.retAttrs =
      .ok (.bv 32 (.value (BitVec.ofNat 32 l))) := by
  simp only [widDeclOk, Bool.and_eq_true] at hd
  have h' : ∀ a ∈ d.retAttrs, retAttrOk a = true := by simpa using hd.2
  match hr : d.retAttrs, h' with
  | [], _ => rfl
  | [a], h' => exact retAttr_single l hl (h' a List.mem_cons_self)
  | a :: b :: rest, h' =>
    show applyValueAttrsSeq dl mem _ _ (orderValueAttrs (a :: b :: rest)) = _
    exact retAttrsSeq_id l hl _ (fun x hx => by
      simp only [orderValueAttrs, List.mem_append, List.mem_filter] at hx
      rcases hx with ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact h' x hx)

/-- **Every access of the kernel is aligned and in bounds**: the slot of work-item `l < 32` in a
buffer passes `verifyMemAccess` (4 bytes, alignment 4) as a load and as a store, at offset
`4 l` of the buffer's 128-byte object. -/
theorem access_in_bounds {sp : EWSpec} {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (L : Layout sp bases) (bytes : Nat → Array MemByte) {k : Nat}
    (hk : isPtrAt sp.params k = true) (l : Fin 32) (isStore : Bool) :
    (L.M bytes).verifyMemAccess (slotP (L.ι k) (bases k) l.val) 4 4 isStore =
      .ok (bufObj (L.ι k + 1) (bases k) (bytes k), 4 * l.val) ∧ 4 * l.val + 4 ≤ 128 :=
  ⟨verify_slot _ _ _ _ _ _ (L.get bytes k hk) (L.inacc bytes) (hB.align k hk) (hB.fits k hk)
    l.isLt, by omega⟩

/-- The work-items of the list run one after another in the full environment, each from the
memory the previous one left, each run its call's only behaviour. -/
inductive SeqRunE (fns : AssocMap FunctionId Definition) (decls : AssocMap FunctionId Declaration)
    (D : Definition) (dl : DataLayout) {sp : EWSpec} {bases : Nat → BitVec 64}
    (L : Layout sp bases) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    List Nat → Array MemByte → Array MemByte → Prop
  | nil (b : Array MemByte) : SeqRunE fns decls D dl L bufs args [] b b
  | cons {i : Nat} {is : List Nat} {b b₁ b₂ : Array MemByte} :
      DetHalts .void (memL L bufs b₁) (callE fns decls L D dl bufs args b i) →
      SeqRunE fns decls D dl L bufs args is b₁ b₂ → SeqRunE fns decls D dl L bufs args (i :: is) b b₂

theorem seqRunE_ofX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (L : Layout sp bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32)
    (hobl : OblsHold obls bufs args) :
    ∀ (is : List Nat) (w : Fin 32 → BitVec 32), (∀ i ∈ is, i < 32) → is.Nodup →
      (∀ j : Fin 32, j.val ∈ is → w j = bufs sp.out j) →
      SeqRunE fns decls D dl L bufs args is (bufOf w)
        (bufOf (fun j => if j.val ∈ is then outWords sp bufs args j else w j))
  | [], w, _, _, _ => by simpa using SeqRunE.nil (bufOf w)
  | i :: is, w, hlt, hnd, hw => by
    have hi : i < 32 := hlt i List.mem_cons_self
    have hnd' := List.nodup_cons.1 hnd
    have hl := lane_detHaltsEX h hB L hLwf henv bufs args hobl w ⟨i, hi⟩ (hw _ List.mem_cons_self)
    have ih := seqRunE_ofX h hB L hLwf henv bufs args hobl is
      (setW w ⟨i, hi⟩ (outWords sp bufs args ⟨i, hi⟩))
      (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) hnd'.2 (fun j hj => by
        have hne : j ≠ ⟨i, hi⟩ := fun he => hnd'.1 (by subst he; exact hj)
        simp only [setW, hne, ite_false]
        exact hw j (List.mem_cons_of_mem _ hj))
    have heq : (fun j : Fin 32 => if j.val ∈ is then outWords sp bufs args j
        else setW w ⟨i, hi⟩ (outWords sp bufs args ⟨i, hi⟩) j) =
        (fun j : Fin 32 => if j.val ∈ i :: is then outWords sp bufs args j else w j) := by
      funext j
      by_cases hj : j.val ∈ is
      · simp [hj]
      · by_cases hji : j = ⟨i, hi⟩
        · subst hji; simp [setW]
        · have : j.val ≠ i := fun he => hji (Fin.ext he)
          simp [hj, setW, hji, this]
    rw [heq] at ih
    exact .cons hl ih

theorem seqRunE_of {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) {bases : Nat → BitVec 64} (hB : SrcBases sp bases)
    (L : Layout sp bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    ∀ (is : List Nat) (w : Fin 32 → BitVec 32), (∀ i ∈ is, i < 32) → is.Nodup →
      (∀ j : Fin 32, j.val ∈ is → w j = bufs sp.out j) →
      SeqRunE fns decls D dl L bufs args is (bufOf w)
        (bufOf (fun j => if j.val ∈ is then outWords sp bufs args j else w j)) :=
  seqRunE_ofX (srcAnalyze_X h) hB L hLwf henv bufs args (fun _ _ ho => by cases ho)

/-- **Definedness of the full module.** For an analysed kernel and the tables of a module that
`envOk` accepts, with the full module's layouts `Lf` (well-formed memory):

1. every work-item call on every input of the contract has a result, and every result is a
   normal completion (`SourceDefined`: no UB, no stuck state, no infinite run);
2. the return attributes of the intrinsic's declaration keep every work-item ID 0 to 31;
3. every access is aligned and inside its 128-byte buffer;
4. for every input of the contract, the 32 work-items in any order end with
   `out = outWords sp bufs args`. -/
theorem full_source_defined {D : Definition} {dl : DataLayout} {sp : EWSpec}
    (h : srcAnalyze D dl = some sp) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envOk fns decls = true)
    (Lf : (bases : Nat → BitVec 64) → Layout sp bases)
    (hLwf : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    SourceDefined (LaneIn.ok sp) (fullBeh fns decls D dl sp Lf) ∧
    (∃ d, decls.get? widName = some d ∧ ∀ (l : Fin 32) (mem : MemoryState),
      applyValueAttrsPure dl mem (.int 32) (.bv 32 (.value (BitVec.ofNat 32 l.val))) d.retAttrs =
        .ok (.bv 32 (.value (BitVec.ofNat 32 l.val)))) ∧
    (∀ bases, SrcBases sp bases → ∀ (bytes : Nat → Array MemByte) (k : Nat),
      isPtrAt sp.params k = true → ∀ (l : Fin 32) (isStore : Bool),
      ((Lf bases).M bytes).verifyMemAccess (slotP ((Lf bases).ι k) (bases k) l.val) 4 4 isStore =
        .ok (bufObj ((Lf bases).ι k + 1) (bases k) (bytes k), 4 * l.val)) ∧
    (∀ bases, SrcBases sp bases → ∀ (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32)
      (order : List Nat), order.Perm (List.range 32) →
      SeqRunE fns decls D dl (Lf bases) bufs args order (bufOf (bufs sp.out))
        (bufOf (outWords sp bufs args))) := by
  have henv' := envAllow_of_envOk henv
  refine ⟨fun i hi => ?_, ?_, fun bases hB bytes k hk l st =>
    (access_in_bounds hB (Lf bases) bytes hk l st).1, fun bases hB bufs args order hperm => ?_⟩
  · have key := callE_results h hi (Lf i.bases) (hLwf _ hi.1) henv'
    exact ⟨⟨_, (key _).2 rfl⟩, fun r hr => ⟨_, (key r).1 hr⟩⟩
  · simp only [envOk, Bool.and_eq_true] at henv
    obtain ⟨-, -, h2⟩ := henv
    split at h2
    · rename_i d hd
      exact ⟨d, hd, fun l mem => declRet_id h2 l.val l.isLt⟩
    · cases h2
  · have hr := seqRunE_of h hB (Lf bases) (hLwf bases hB) henv' bufs args order (bufs sp.out)
      (fun i hi => List.mem_range.1 (hperm.subset hi)) (hperm.nodup_iff.2 List.nodup_range)
      (fun _ _ => rfl)
    have heq : (fun j : Fin 32 => if j.val ∈ order then outWords sp bufs args j
        else bufs sp.out j) = outWords sp bufs args := by
      funext j
      rw [ite_eq_left (hperm.mem_iff.2 (List.mem_range.2 j.isLt))]
    rw [heq] at hr
    exact hr

/-! ## The full module with obligations -/

/-- **The full module's sequential run with obligations.** For a definition that `srcAnalyzeX`
maps to `(sp, obls)` and the tables of a module that `envOk` accepts, with the full module's
layouts `Lf` (well-formed memory): for bases with the contract `SrcBases`, any launch content
`bufs` and `i32` arguments `args` on which every obligation holds in every work-item
(`OblsHold`), the 32 work-items in any order end with `out = outWords sp bufs args`. -/
theorem full_seqRunX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envOk fns decls = true)
    (Lf : (bases : Nat → BitVec 64) → Layout sp bases)
    (hLwf : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    ∀ bases, SrcBases sp bases → ∀ (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32),
      OblsHold obls bufs args → ∀ (order : List Nat), order.Perm (List.range 32) →
      SeqRunE fns decls D dl (Lf bases) bufs args order (bufOf (bufs sp.out))
        (bufOf (outWords sp bufs args)) := by
  intro bases hB bufs args hobl order hperm
  have hr := seqRunE_ofX h hB (Lf bases) (hLwf bases hB) (envAllow_of_envOk henv) bufs args hobl
    order (bufs sp.out) (fun i hi => List.mem_range.1 (hperm.subset hi))
    (hperm.nodup_iff.2 List.nodup_range) (fun _ _ => rfl)
  have heq : (fun j : Fin 32 => if j.val ∈ order then outWords sp bufs args j
      else bufs sp.out j) = outWords sp bufs args := by
    funext j
    rw [ite_eq_left (hperm.mem_iff.2 (List.mem_range.2 j.isLt))]
  rw [heq] at hr
  exact hr

/-- The contract of a work-item's call with obligations: `LaneIn.ok`, and every obligation
holds in every work-item (`OblsHold`). -/
def LaneIn.okX (sp : EWSpec) (obls : List Obl) (i : LaneIn) : Prop :=
  i.ok sp ∧ OblsHold obls i.bufs i.args

/-- `callE_results` with obligations: in any environment, on an input where every obligation
holds, the results of the call are exactly `done (some (laneOut sp i))`. -/
theorem callE_resultsX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) {i : LaneIn} (hi : i.okX sp obls)
    (L : Layout sp i.bases) (hLwf : ∀ bytes, (L.M bytes).WellFormed)
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envAllow fns decls = true) (r : Result (Option (Array MemByte))) :
    runResult llvmRel isHalted (outObs L) (callE fns decls L D dl i.bufs i.args (bufOf i.w) i.l.val) r
      ↔ r = .done (some (laneOut sp i)) := by
  have hd := lane_detHaltsEX h hi.1.1 L hLwf henv i.bufs i.args hi.2 i.w i.l hi.1.2
  obtain ⟨n, hp'⟩ := detPath_isHalted hd
  have hout : isPtrAt sp.params sp.out = true := by
    have := (analyzedX h).1.wf
    simp only [EWSpec.wf, Bool.and_eq_true] at this
    exact this.1
  rw [hp'.runResult_iff, outObs_memL L hout]
  exact Iff.rfl

/-- **Projection theorem with obligations** (`projection_refines_full` for `srcAnalyzeX`): on
every input of the contract where every obligation holds (`LaneIn.okX`), the full call and the
projected call `laneCall` have the same results. -/
theorem projection_refines_fullX {D : Definition} {dl : DataLayout} {sp : EWSpec}
    {obls : List Obl} (h : srcAnalyzeX D dl = some (sp, obls))
    {fns : AssocMap FunctionId Definition} {decls : AssocMap FunctionId Declaration}
    (henv : envOk fns decls = true) (Lf : (bases : Nat → BitVec 64) → Layout sp bases)
    (hLwf : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    Equiv (LaneIn.okX sp obls) (fullBeh fns decls D dl sp Lf) (projBeh D dl sp) := by
  have hout : isPtrAt sp.params sp.out = true := by
    have := (analyzedX h).1.wf
    simp only [EWSpec.wf, Bool.and_eq_true] at this
    exact this.1
  have key : ∀ i, i.okX sp obls → ∀ r, fullBeh fns decls D dl sp Lf i r ↔ projBeh D dl sp i r := by
    intro i hi r
    simp only [fullBeh, projBeh, laneCall_eq]
    rw [callE_resultsX h hi _ (hLwf _ hi.1.1) (envAllow_of_envOk henv),
      callE_resultsX h hi _ (memOf_wf hi.1.1 hout) envAllow_empty]
  exact ⟨fun i hi o ho => (key i hi o).2 ho, fun i hi o ho => (key i hi o).1 ho⟩

/-- **Definedness of the full module with obligations** (`full_source_defined` for
`srcAnalyzeX`): every work-item call on every input of the contract where every obligation
holds (`LaneIn.okX`) has a result, and every result is a normal completion; the 32 work-items
in any order end with `out = outWords sp bufs args` (`full_seqRunX`). -/
theorem full_source_definedX {D : Definition} {dl : DataLayout} {sp : EWSpec} {obls : List Obl}
    (h : srcAnalyzeX D dl = some (sp, obls)) {fns : AssocMap FunctionId Definition}
    {decls : AssocMap FunctionId Declaration} (henv : envOk fns decls = true)
    (Lf : (bases : Nat → BitVec 64) → Layout sp bases)
    (hLwf : ∀ bases, SrcBases sp bases → ∀ bytes, ((Lf bases).M bytes).WellFormed) :
    SourceDefined (LaneIn.okX sp obls) (fullBeh fns decls D dl sp Lf) ∧
    (∀ bases, SrcBases sp bases → ∀ (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32),
      OblsHold obls bufs args → ∀ (order : List Nat), order.Perm (List.range 32) →
      SeqRunE fns decls D dl (Lf bases) bufs args order (bufOf (bufs sp.out))
        (bufOf (outWords sp bufs args))) := by
  refine ⟨fun i hi => ?_, full_seqRunX h henv Lf hLwf⟩
  have key := callE_resultsX h hi (Lf i.bases) (hLwf _ hi.1.1) (envAllow_of_envOk henv)
  exact ⟨⟨_, (key _).2 rfl⟩, fun r hr => ⟨_, (key r).1 hr⟩⟩

/-- The full module's layouts of `rjdiff`: the module memory `base`, the buffers at
`rjdiffIds`, the next address `A bases`. -/
def rjdiffLayout {sp : EWSpec} (base : MemoryState) (A : (Nat → BitVec 64) → Nat)
    (hF : ∀ bases, FullOk sp bases base (rjdiffIds base.nextAllocId sp.params)
      (base.nextAllocId + sp.params.countP Param.isPtr) (A bases))
    (hout : isPtrAt sp.params sp.out = true) (bases : Nat → BitVec 64) : Layout sp bases :=
  fullLayout (hF bases) hout

/-! ## Accesses in the run -/

/-- **An access of `srcAccesses` is the slot of its buffer.** In registers that agree with the
abstract registers `Γ` before the instruction `s` (the invariant of the run, `CtxOkI`), each
access of `accOf Γ s` is a `load` or `store` whose pointer register holds the slot of work-item
`l` in buffer `a.param`: the run accesses that buffer and no other. -/
theorem access_sound {ι : Nat → Nat} {ps : List Param} {ρ : Env} {bases : Nat → BitVec 64}
    {l : Nat} {Γ : Ctx} {regs : AssocMap Identifier RegisterValue}
    (hΓ : CtxOkI ι ps ρ bases l Γ regs) (s : SInstr) (a : Access) (ha : a ∈ accOf Γ s) :
    (∃ q, ((∃ dst nu, s = .load dst q nu ∧ a.kind = .read) ∨
      (∃ iid v, s = .store iid v q ∧ a.kind = .write)) ∧
      regs.get? (.local_id q) = some (.ptr 1 (.value (slotP (ι a.param) (bases a.param) l))) ∧
      isPtrAt ps a.param = true) ∨
    (∃ q, ((∃ dst fmf vo so nr site, s = .bload dst fmf q vo so nr site ∧ a.kind = .read) ∨
      (∃ iid fmf v vo so nr site, s = .bstore iid fmf v q vo so nr site ∧ a.kind = .write)) ∧
      regs.get? (.local_id q) = some (.ptr 8 (.value (rsrcPtr (ι a.param) (bases a.param)))) ∧
      isRsrcAt ps a.param = true) := by
  cases s with
  | load dst q nu =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha
      subst ha
      exact .inl ⟨q, Or.inl ⟨dst, nu, rfl, rfl⟩, hΓ.get q _ hq, hΓ.ok q _ hq⟩
    · simp at ha
  | store iid v q =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha
      subst ha
      exact .inl ⟨q, Or.inr ⟨iid, v, rfl, rfl⟩, hΓ.get q _ hq, hΓ.ok q _ hq⟩
    · simp at ha
  | bload dst fmf q vo so nr site =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha
      subst ha
      exact .inr ⟨q, Or.inl ⟨dst, fmf, vo, so, nr, site, rfl, rfl⟩, hΓ.get q _ hq, hΓ.ok q _ hq⟩
    · simp at ha
  | bstore iid fmf v q vo so nr site =>
    simp only [accOf] at ha
    split at ha
    · rename_i k hq
      simp only [List.mem_singleton] at ha
      subst ha
      exact .inr ⟨q, Or.inr ⟨iid, fmf, v, vo, so, nr, site, rfl, rfl⟩, hΓ.get q _ hq, hΓ.ok q _ hq⟩
    · simp at ha
  | _ => simp [accOf] at ha

end RjLLVM.LLVM.Projection
