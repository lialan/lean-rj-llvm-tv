-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.CheckedSync
import RjLLVM.Timing.Completion

/-!
# The checked-async statement of the elementwise kernels (plan §4 C3, §5.2 PR 06)

`EWCheckedAsync D dl B name sp F Full P k0` is the checked-sync statement `EWCheckedSync` (PR 04)
together with the asynchronous wave machine of `RjLLVM.Timing.Async` on the body `P` of the
kernel text `ewText body` (the words that the loader places at the entry: prologue, body,
`s_endpgm`). `k0` is the index of the body's first instruction in the effect list of the text.

* `code`: `P` is the body (`BodyFacts` on the body words), the decoded text at the body indices
  is `P`, and the timing check of the kernel text accepts it (`asyncOkB`, with `timingOk`); the
  effect list `ewEffects body` of the text is `ScoreboardSafe` (`check_sound`).
* `asyncSafe` (**AllPrefixesSafe**): in every reachable state of the asynchronous machine, from
  the body entry of every input and environment, the next issue meets `SafeIssue` against the
  outstanding requests (no read of a not-ready register, no write of a pending destination or of
  a source that is not captured, no conflicting memory access).
* `asyncRefinesSync` (**AsyncRefinesSync**): every complete asynchronous run (`Halted`) ends in
  the state of the synchronous run `trun P` of the body: the same register cells (other than the
  PC) and the same memory bytes.
* `asyncObs`: for every input of the contract and every environment of the model
  (`NoExternalReleases`), a complete asynchronous run ends with the memory of the actual machine
  run's unique halt from the launched state (`mstep`), and its observation is the source's
  observation `ewObs sp F i`. With `sync`, the refinement of PR 04 transfers.
* `asyncComplete` (**AllFairRunsComplete**): every run that is `Fair` reaches `Halted`; and
  `asyncCanComplete`: some run reaches `Halted`.
* `assumptions`: the named assumptions of `WStep` (`asyncAssumptions`: A-ASYNC, A-CAPTURE,
  A-WAIT0, A-STORE-VIS, A-PREFETCH, A-END), entries of `RjLLVM.Timing.assumptions`. Fairness is
  the hypothesis `Fair` of `asyncComplete` only; the environment model `NoExternalReleases` is
  the hypothesis of `asyncObs` and the field `envModel`.

**The lean-rj-isa asynchronous mode** (`RjIsa.Machine.AsyncMode`; `RjLLVM.Timing.IsaAsync`) on
the body: the program `isaProg (ewAProg body P k0)` of the lean-rj-isa operations of `P`, then
`s_endpgm`, from the same body entry.

* `isaProject`: every reachable state of the mode projects (`toW`) onto a reachable state of
  `WStep`.
* `isaSafe`, `isaRefinesSync`, `isaObs`: safety, the final state of the synchronous run, and the
  machine's halt and the source's observation, for every reachable (halted) state of the mode.
* `isaComplete`, `isaCanComplete`: lean-rj-isa's progress (`AsyncMode.fair_run_halts` with
  lean-rj-isa's `AsyncMode.Fair`, `AsyncMode.can_halt`).
* `isaModel`: A-ASYNC, A-WAIT0, A-END are theorems about the mode (`isaCovered`); A-CAPTURE,
  A-STORE-VIS, A-PREFETCH stay (`isaAssumptions`); the mode's own assumptions are R-CAPTURE and
  R-DATA (`AsyncMode.assumed`).

`ew_trun_halt`: the bytes of the synchronous run `trun P` of the body are the bytes of the
actual machine's halt (from `ew_launch_halt` and `run_sound`: both are the launched bytes with
the 128 output bytes of `r.expr`). `ew_checked_async` derives `EWCheckedAsync` from the facts of
`ew_checked_sync` and the Boolean check `asyncOkB`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Refinement.Async

open LeanNanoLlvm.AST (Definition DataLayout)
open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.MemLift (AccessOk DataAccess Bytes MInv)
open RjIsa.Logic.Cdna5.Lift (mstep noExit LaneAsc lstoreMem_asc lstoreMem_out)
open RjLLVM.Gen RjLLVM.Gen.Target RjLLVM.Gen.Source
open RjLLVM.Refinement.TV3
open RjLLVM.Timing (SafeIssue Pend checkOk ScoreboardSafe)
open RjLLVM.Timing.Async

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The asynchronous program of a kernel -/

/-- The effect list of the kernel text of `body`. -/
abbrev ewEffects (body : Array (BitVec 32)) : List RjLLVM.Timing.Eff := textEffects (ewText body)

/-- The asynchronous program of the body `P` of `body`, at index `k0` of the effect list. -/
abbrev ewAProg (body : Array (BitVec 32)) (P : List TI) (k0 : Nat) : WProg :=
  ⟨P, ewEffects body, k0⟩

/-- The requests of the prologue that are outstanding at the body's entry. -/
abbrev ewBase (body : Array (BitVec 32)) (P : List TI) (k0 : Nat) : List Pend :=
  prefixOut (ewAProg body P k0)

/-! ## The synchronous bytes are the machine's -/

section Entry

variable {sp : EWSpec} {body : Array (BitVec 32)}

set_option maxHeartbeats 1000000 in
/-- **The bytes of the synchronous run are the bytes of the machine's halt.** For a machine
state `st` that meets the entry assumption on an input of the contract, and every environment of
the model, the machine halts from `st` in `v`, its only finished outcome, and the memory of `v`
is the memory of `trun r.prog` from the body entry. -/
theorem ew_trun_halt_entry {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) {bufs : Nat → Fin 32 → BitVec 32}
    {args : Nat → BitVec 32} {b : Nat} {st : Isa.cdna5.State cfg}
    (hE : AbiEntry (ewText body) sp.params bases bufs args b st) {inp : Inputs}
    (hrel : NoExternalReleases inp) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      v.cu.mem.vm.mem.get = (trun r.prog (bodyEntryE st inp)).2 := by
  have hpo : isPtrAt sp.params r.out = true := hout ▸ hptr
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ := ew_entry_halt hc hE
    (ew_kernel htgt hfacts) hkr (fun k hk => (hloads k hk).1) hpo hrel
  obtain ⟨-, A, hA, hAout, hkm, hld⟩ := tgtAnalyze_spec htgt
  let M := st.cu.mem.vm.mem.get
  let s0 := RjLLVM.Fill.prologueWave (s0E st inp)
  have hP : ∀ k, isPtrAt sp.params k = true → argPtr sp.params M s0 k = BitVec.ofNat 64 (bases k) :=
    fun k hk => by
      show argPtr _ _ (RjLLVM.Fill.prologueWave _) _ = _
      rw [argPtr_prologueWave, s0E_argPtr hc hE inp hk]
  have hex : ∀ l < 32, (execOf s0).getLsbD l = true := fun l hl => by
    show (execOf (RjLLVM.Fill.prologueWave _)).getLsbD l = true
    rw [RjLLVM.Fill.execOf_prologueWave, s0E_exec hE inp]
    revert l; decide
  have hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l := fun l hl => by
    show (RjLLVM.Fill.prologueWave _).readCell _ = _
    rw [RjLLVM.Fill.prologueWave_vgpr0, s0E_readCell]
    exact hE.v0 l hl
  have hB : Bnd sp.params st.cu.mem.vm.layout M s0 A := by
    refine ⟨?_, fun p hp => ?_, fun p e he => ?_, ?_, ?_⟩
    · show AccessOk _ ⟨.read, RjLLVM.Fill.kernAddr (RjLLVM.Fill.prologueWave _), _⟩
      rw [RjLLVM.Fill.kernAddr_prologueWave, hkm]
      exact abiEntry_kargAcc hE inp hkr
    · rw [hld] at hp
      rw [hP p (hloads p hp).1]
      exact abiEntry_bufAcc hc hE (hloads p hp).1 .read (.inl rfl)
    · rw [hAout, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [hout, hP _ hptr]
      exact abiEntry_bufAcc hc hE hptr .write (.inr rfl)
    · show execOf (RjLLVM.Fill.prologueWave _) = _
      rw [RjLLVM.Fill.execOf_prologueWave, s0E_exec hE inp]
    · have := s0E_vsharp hc hE inp
      simp only [VSharpOk] at this ⊢
      rw [show RjLLVM.Fill.kernAddr s0 = RjLLVM.Fill.kernAddr (s0E st inp) from
        RjLLVM.Fill.kernAddr_prologueWave _]
      exact this
  obtain ⟨-, hR⟩ := run_sound (L := st.cu.mem.vm.layout) hex r.prog hA (rel_init sp.params M hv) hB
  obtain ⟨a, byte, ha, hbyte, hmem⟩ := hR.mem1 r.out r.expr hAout
  have hf := hc.fits r.out hpo
  have ha' : ∀ l < 32, a l = bases r.out + 4 * l := fun l hl => by
    rw [ha l hl, hP _ hpo, toNat_ofNat_of_fits hf]
  have hasc : LaneAsc (execOf s0) a 4 := by
    intro p l hpl hl _ _
    rw [ha' p (by omega), ha' l hl]
    omega
  refine ⟨v, hrun, huniq, funext fun x => ?_⟩
  show v.cu.mem.vm.mem.get x = (trun r.prog (s0, M)).2 x
  rw [hmem]
  by_cases hx : bases r.out ≤ x ∧ x < bases r.out + 128
  · have hl : (x - bases r.out) / 4 < 32 := by omega
    have hj : (x - bases r.out) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hxe : x = bases r.out + 4 * ((x - bases r.out) / 4) + (x - bases r.out) % 4 := by omega
    rw [hxe, hbytes _ hl _ hj, ← ha' _ hl, lstoreMem_asc hasc hl (hex _ hl) hj, hbyte _ hl _ hj]
    show _ = RjLLVM.Fill.dwordByte (r.expr.eval (tgtEnv sp.params M (RjLLVM.Fill.prologueWave _) _)) _
    rw [tgtEnv_prologueWave]
  · rw [hframe x (by omega)]
    refine (lstoreMem_out fun l hl _ hc' => ?_).symm
    rw [ha' l hl] at hc'
    omega

end Entry

section EW

variable {B : ByteArray} {name : String} {sp : EWSpec} {body : Array (BitVec 32)}

/-- **The bytes of the synchronous run are the bytes of the machine's halt**, at the launched
state (`ew_trun_halt_entry`). -/
theorem ew_trun_halt (F : ObjFacts B name sp.params body) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F bases bufs args) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (stR F bases bufs args) o → o.Done →
        o = .halt v) ∧
      v.cu.mem.vm.mem.get = (trun r.prog (bodyEntry F bases bufs args inp)).2 :=
  ew_trun_halt_entry htgt hfacts hkr hloads hout hptr hc (ew_launch_abiEntry F bufs args hc) hrel

end EW

/-! ## The statement -/

/-- **The checked-async content at the entry** (no code object): the fields of
`EWCheckedAsync`, with `EWCheckedSyncAt` for `sync`, for the target from the entry states `init`
(code addresses `eb`). -/
structure EWCheckedAsyncAt (D : Definition) (dl : DataLayout) (sp : EWSpec)
    (body : Array (BitVec 32)) (eb : EWIn → Nat) (init : EWIn → Isa.cdna5.State cfg)
    (Full : Beh EWIn (Result TV3.Obs)) (P : List TI) (k0 : Nat) : Prop where
  sync : EWCheckedSyncAt D dl sp body eb init Full
  code : (∀ b, BodyFacts b body 0 P) ∧ asyncOkB (ewText body) k0 P = true ∧
    (∃ ds, RjLLVM.Timing.decodeText (ewText body) = .ok ds ∧
      RjLLVM.Timing.effects ds = .ok (ewEffects body) ∧ bodyOpsB ds k0 P = true) ∧
    checkOk (ewEffects body) = true ∧ ScoreboardSafe (ewEffects body)
  asyncSafe : ∀ (i : EWIn) (inp : Inputs) (st : WState),
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) st → st.ended = false →
    ∀ e, (ewEffects body)[k0 + st.k]? = some e →
      SafeIssue e (ewBase body P k0 ++ st.pends k0)
  asyncRefinesSync : ∀ (i : EWIn) (inp : Inputs) (st : WState),
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) st → st.Halted →
    (∀ x, x ≠ .pcLo → x ≠ .pcHi →
      st.s.readCell x = (trun P (bodyEntryE (init i) inp)).1.readCell x) ∧
    st.M = (trun P (bodyEntryE (init i) inp)).2
  asyncObs : ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp → ∀ st : WState,
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) st → st.Halted →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
      v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObsAt sp init i
  asyncComplete : ∀ (i : EWIn) (inp : Inputs) (f : Nat → WState),
    WRun (ewAProg body P k0) (bodyEntryE (init i) inp) f → Fair f → ∃ n, (f n).Halted
  asyncCanComplete : ∀ (i : EWIn) (inp : Inputs), ∃ st,
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) st ∧ st.Halted
  assumptions : asyncAssumptions =
      ["A-ASYNC", "A-CAPTURE", "A-WAIT0", "A-STORE-VIS", "A-PREFETCH", "A-END"] ∧
    ∀ a ∈ asyncAssumptions, a ∈ RjLLVM.Timing.assumptions.map (·.1)
  envModel : ∀ i p, (ewTgtAt init).init i p → NoExternalReleases p.1
  isaProject : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st →
    WReach (ewAProg body P k0) (bodyEntryE (init i) inp) (toW (ewAProg body P k0) st)
  isaSafe : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st →
    st.ended = false → ∀ e, (ewEffects body)[k0 + st.k]? = some e →
      SafeIssue e (ewBase body P k0 ++ (toW (ewAProg body P k0) st).pends k0)
  isaRefinesSync : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st →
    st.Halted →
    (∀ x, x ≠ .pcLo → x ≠ .pcHi →
      st.s.readCell x = (trun P (bodyEntryE (init i) inp)).1.readCell x) ∧
    st.M = (trun P (bodyEntryE (init i) inp)).2
  isaObs : ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp → ∀ st : AsyncMode.State cfg,
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st →
    st.Halted →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done →
        o = .halt v) ∧
      v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObsAt sp init i
  isaComplete : ∀ (i : EWIn) (inp : Inputs) (f : Nat → AsyncMode.State cfg),
    AsyncMode.Run (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) f →
    AsyncMode.Fair f → ∃ n, (f n).Halted
  isaCanComplete : ∀ (i : EWIn) (inp : Inputs), ∃ st,
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntryE (init i) inp) st ∧
      st.Halted
  isaModel : isaCovered = ["A-ASYNC", "A-WAIT0", "A-END"] ∧
    isaAssumptions = ["A-CAPTURE", "A-STORE-VIS", "A-PREFETCH"] ∧
    (∀ a ∈ asyncAssumptions, a ∈ isaCovered ∨ a ∈ isaAssumptions) ∧
    AsyncMode.assumed = ["R-CAPTURE", "R-DATA"]

section At

variable {D : Definition} {dl : DataLayout} {sp : EWSpec} {body : Array (BitVec 32)}
  {eb : EWIn → Nat} {init : EWIn → Isa.cdna5.State cfg}

/-- **The checked-async content at the entry**: the checked-sync content, the `TV3At` instance,
the entry assumption on the contract, and the Boolean check `asyncOkB` of the kernel text. -/
theorem ew_checked_async_at {Full : Beh EWIn (Result TV3.Obs)}
    (hsync : EWCheckedSyncAt D dl sp body eb init Full) (h3 : TV3At D dl sp init)
    (hE : ∀ i, ewC sp i → AbiEntry (ewText body) sp.params i.bases i.bufs i.args (eb i) (init i))
    (hptr : isPtrAt sp.params sp.out = true) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hout : r.out = sp.out) {k0 : Nat} (hck : asyncOkB (ewText body) k0 r.prog = true) :
    EWCheckedAsyncAt D dl sp body eb init Full r.prog k0 := by
  obtain ⟨ds, hd, hEf, hops, hcheck, hsafe, hA, hb, hbase, hisa⟩ := async_of_text hck
  have hobs : ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp → ∀ st : WState,
      WReach (ewAProg body r.prog k0) (bodyEntryE (init i) inp) st → st.Halted →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
        v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObsAt sp init i := by
    intro i hi inp hrel st hr hH
    obtain ⟨v, hrun, huniq, hvm⟩ :=
      ew_trun_halt_entry htgt hfacts hkr hloads hout hptr hi (hE i hi) hrel
    have hM := (async_refines_sync hA hb hbase hsafe hr hH).2
    obtain ⟨-, hin, htv⟩ := h3.2 i hi
    obtain ⟨v', hrun', huniq', hbytes', hframe'⟩ := htv inp hrel
    have hvv : Outcome.halt v = .halt v' := huniq' _ hrun trivial
    injection hvv with hvv
    subst hvv
    refine ⟨v, hrun, huniq, by rw [hvm, hM], ?_⟩
    rw [hM, ← hvm]
    exact obs_eq hptr hi hin hbytes' hframe'
  refine ⟨hsync, ⟨hfacts, hck, ⟨ds, hd, hEf, hops⟩, hcheck, hsafe⟩, ?_, ?_, hobs, ?_, ?_,
    ⟨rfl, asyncAssumptions_named⟩, hsync.envModel, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨rfl, rfl, isa_assumptions_split.1, AsyncMode.assumed_eq⟩⟩
  · intro i inp st hr hend e he
    exact async_safe hA hb hbase hsafe hr hend he
  · intro i inp st hr hH
    exact async_refines_sync hA hb hbase hsafe hr hH
  · intro i inp f hrun hfair
    exact fair_run_halts hrun hfair
  · intro i inp
    exact can_halt hA _
  · intro i inp st hr
    exact (isa_reach hA hisa hr).2
  · intro i inp st hr hend e he
    exact isa_safe hA hisa hb hbase hsafe hr hend he
  · intro i inp st hr hH
    exact isa_refines_sync hA hisa hb hbase hsafe hr hH
  · intro i hi inp hrel st hr hH
    exact hobs i hi inp hrel _ (isa_reach hA hisa hr).2 (isa_halted hisa hr hH)
  · intro i inp f hrun hfair
    exact isa_fair_halts hA hrun hfair
  · intro i inp
    exact isa_can_halt hA _

end At

/-- **The checked-async statement of an elementwise kernel** (module docstring). -/
structure EWCheckedAsync (D : Definition) (dl : DataLayout) (B : ByteArray) (name : String)
    (sp : EWSpec) {body : Array (BitVec 32)} (F : ObjFacts B name sp.params body)
    (Full : Beh EWIn (Result TV3.Obs)) (P : List TI) (k0 : Nat) : Prop where
  sync : EWCheckedSync D dl B name sp F Full
  code : (∀ b, BodyFacts b body 0 P) ∧ asyncOkB (ewText body) k0 P = true ∧
    (∃ ds, RjLLVM.Timing.decodeText (ewText body) = .ok ds ∧
      RjLLVM.Timing.effects ds = .ok (ewEffects body) ∧ bodyOpsB ds k0 P = true) ∧
    checkOk (ewEffects body) = true ∧ ScoreboardSafe (ewEffects body)
  asyncSafe : ∀ (i : EWIn) (inp : Inputs) (st : WState),
    WReach (ewAProg body P k0) (bodyEntry F i.bases i.bufs i.args inp) st → st.ended = false →
    ∀ e, (ewEffects body)[k0 + st.k]? = some e →
      SafeIssue e (ewBase body P k0 ++ st.pends k0)
  asyncRefinesSync : ∀ (i : EWIn) (inp : Inputs) (st : WState),
    WReach (ewAProg body P k0) (bodyEntry F i.bases i.bufs i.args inp) st → st.Halted →
    (∀ x, x ≠ .pcLo → x ≠ .pcHi →
      st.s.readCell x = (trun P (bodyEntry F i.bases i.bufs i.args inp)).1.readCell x) ∧
    st.M = (trun P (bodyEntry F i.bases i.bufs i.args inp)).2
  asyncObs : ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp → ∀ st : WState,
    WReach (ewAProg body P k0) (bodyEntry F i.bases i.bufs i.args inp) st → st.Halted →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) o → o.Done →
        o = .halt v) ∧
      v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObs sp F i
  asyncComplete : ∀ (i : EWIn) (inp : Inputs) (f : Nat → WState),
    WRun (ewAProg body P k0) (bodyEntry F i.bases i.bufs i.args inp) f → Fair f →
    ∃ n, (f n).Halted
  asyncCanComplete : ∀ (i : EWIn) (inp : Inputs), ∃ st,
    WReach (ewAProg body P k0) (bodyEntry F i.bases i.bufs i.args inp) st ∧ st.Halted
  assumptions : asyncAssumptions =
      ["A-ASYNC", "A-CAPTURE", "A-WAIT0", "A-STORE-VIS", "A-PREFETCH", "A-END"] ∧
    ∀ a ∈ asyncAssumptions, a ∈ RjLLVM.Timing.assumptions.map (·.1)
  envModel : ∀ i p, (ewTgt F).init i p → NoExternalReleases p.1
  isaProject : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntry F i.bases i.bufs i.args inp) st →
    WReach (ewAProg body P k0) (bodyEntry F i.bases i.bufs i.args inp) (toW (ewAProg body P k0) st)
  isaSafe : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntry F i.bases i.bufs i.args inp) st →
    st.ended = false → ∀ e, (ewEffects body)[k0 + st.k]? = some e →
      SafeIssue e (ewBase body P k0 ++ (toW (ewAProg body P k0) st).pends k0)
  isaRefinesSync : ∀ (i : EWIn) (inp : Inputs) (st : AsyncMode.State cfg),
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntry F i.bases i.bufs i.args inp) st →
    st.Halted →
    (∀ x, x ≠ .pcLo → x ≠ .pcHi →
      st.s.readCell x = (trun P (bodyEntry F i.bases i.bufs i.args inp)).1.readCell x) ∧
    st.M = (trun P (bodyEntry F i.bases i.bufs i.args inp)).2
  isaObs : ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp → ∀ st : AsyncMode.State cfg,
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntry F i.bases i.bufs i.args inp) st →
    st.Halted →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) o → o.Done →
        o = .halt v) ∧
      v.cu.mem.vm.mem.get = st.M ∧ tgtObs st.M = ewObs sp F i
  isaComplete : ∀ (i : EWIn) (inp : Inputs) (f : Nat → AsyncMode.State cfg),
    AsyncMode.Run (isaProg (ewAProg body P k0)) (bodyEntry F i.bases i.bufs i.args inp) f →
    AsyncMode.Fair f → ∃ n, (f n).Halted
  isaCanComplete : ∀ (i : EWIn) (inp : Inputs), ∃ st,
    AsyncMode.Reach (isaProg (ewAProg body P k0)) (bodyEntry F i.bases i.bufs i.args inp) st ∧
      st.Halted
  isaModel : isaCovered = ["A-ASYNC", "A-WAIT0", "A-END"] ∧
    isaAssumptions = ["A-CAPTURE", "A-STORE-VIS", "A-PREFETCH"] ∧
    (∀ a ∈ asyncAssumptions, a ∈ isaCovered ∨ a ∈ isaAssumptions) ∧
    AsyncMode.assumed = ["R-CAPTURE", "R-DATA"]

variable {D : Definition} {dl : DataLayout} {B : ByteArray} {name : String} {sp : EWSpec}
  {body : Array (BitVec 32)} {F : ObjFacts B name sp.params body}

/-- **The checked-async theorem of the generated class.** The facts of `ew_checked_sync`, its
result, the `EWTV3` instance, and the Boolean check `asyncOkB` of the kernel text give
`EWCheckedAsync`. -/
theorem ew_checked_async {Full : Beh EWIn (Result TV3.Obs)}
    (hsync : EWCheckedSync D dl B name sp F Full) (h3 : EWTV3 D dl B name sp F)
    (hptr : isPtrAt sp.params sp.out = true) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096) (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out)
    (hout : r.out = sp.out) {k0 : Nat} (hck : asyncOkB (ewText body) k0 r.prog = true) :
    EWCheckedAsync D dl B name sp F Full r.prog k0 :=
  have hA := ew_checked_async_at hsync.toAt h3.toAt (fun _ hi => stF_abiEntry F hi) hptr htgt
    hfacts hkr hloads hout hck
  ⟨hsync, hA.code, hA.asyncSafe, hA.asyncRefinesSync, hA.asyncObs, hA.asyncComplete,
    hA.asyncCanComplete, hA.assumptions, hA.envModel, hA.isaProject, hA.isaSafe,
    hA.isaRefinesSync, hA.isaObs, hA.isaComplete, hA.isaCanComplete, hA.isaModel⟩

end RjLLVM.Refinement.Async
