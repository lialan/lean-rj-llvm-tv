-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.TgtAccess

/-!
# The body run as a sequence of machine states (PR 04)

`ew_tgt_access` checks the accesses of the instruction list `r.prog` from the body's entry
wave and bytes (`progAccesses`). This module ties each instruction of the list to a state of the
actual machine run from the launched state:

`ew_tgt_trace`: for every input of the contract, in every environment of the model, and for
every instruction `j` of the body, there is a state `u` that the machine (`mstep`) reaches from
the launched state `stR` by `next` steps, such that

* the wave of `u` (with the environment's clocks) and its memory bytes are the wave and bytes
  of `trun` on the first `j` instructions, from the body's entry (`bodyEntry`);
* the PC of that wave is the body word `wordOff r.prog j`, and the decoded instruction at that
  word is instruction `j` (`TI.Ok`, from `BodyFacts`);
* every data access of instruction `j` on that wave (`tiAccesses`, every lane in EXEC) is
  `Permitted` by the contract.

The target run is deterministic (`EWTV3.tgt_terminates`), so these states are the states of the
only run. What is not stated: that the machine step from `u` makes exactly the accesses
`tiAccesses` in the VM's own access log (`Vm.log`); see `RjLLVM.Refinement.TgtAccess`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Refinement.TV3

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.MemLift (AccessOk DataAccess Bytes MInv)
open RjIsa.Logic.Cdna5.Lift (mstep)
open RjLLVM.Gen RjLLVM.Gen.Target

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Generic lemmas -/

theorem stepsN_append {σ : Type} {step : σ → σ → Prop} :
    ∀ {m n : Nat} {s t u : σ}, StepsN step m s t → StepsN step n t u → StepsN step (m + n) s u
  | 0, _, _, _, _, .refl _, h => by simpa using h
  | _ + 1, _, _, _, _, .cons h1 h2, h => by
    rw [Nat.add_right_comm]
    exact .cons h1 (stepsN_append h2 h)

/-- A run that ends by an exit is a run of `next` steps to the exit state. -/
theorem steps_of_run_exit {σ : Type} {step : σ → Logic.Step σ} {ex : σ → Bool} :
    ∀ {n : Nat} {s u : σ}, Logic.run step ex n s = .exit u → ∃ k, StepsN (nextRel step) k s u
  | 0, s, u, h => by
    simp only [Logic.run] at h
    split at h
    · cases h; exact ⟨0, .refl _⟩
    · cases h
  | n + 1, s, u, h => by
    simp only [Logic.run] at h
    split at h
    · cases h; exact ⟨0, .refl _⟩
    · cases hs : step s with
      | next t =>
        rw [hs] at h
        obtain ⟨k, hk⟩ := steps_of_run_exit (n := n) h
        exact ⟨k + 1, .cons hs hk⟩
      | _ t => rw [hs] at h; cases h

/-! ## Instructions and words -/

/-- The body word of instruction `j` of `P`. -/
def wordOff (P : List TI) (j : Nat) : Nat := ((P.take j).map TI.size).sum

theorem wordOff_zero (P : List TI) : wordOff P 0 = 0 := by simp [wordOff]

theorem wordOff_succ (i : TI) (P : List TI) (j : Nat) :
    wordOff (i :: P) (j + 1) = i.size + wordOff P j := by
  simp [wordOff]

/-- Instruction `j` of a list with `BodyFacts` is the decoded instruction at its word. -/
theorem bodyFacts_get {b : BitVec 64} {code : Array (BitVec 32)} :
    ∀ {k : Nat} {P : List TI}, BodyFacts b code k P → ∀ j (hj : j < P.length),
      TI.Ok b code (k + wordOff P j) P[j]
  | _, _, .cons hI _, 0, _ => by simpa [wordOff_zero] using hI
  | _, _, .cons (i := i) _ hP, j + 1, hj => by
    have := bodyFacts_get hP j (by simp at hj; omega)
    rw [wordOff_succ, ← Nat.add_assoc]
    simpa using this

theorem trun_take_succ (i : TI) (P : List TI) (j : Nat) (s : WaveState cfg) (M : Bytes) :
    trun ((i :: P).take (j + 1)) (s, M) = trun (P.take j) (i.wave s M, i.mem s M) := rfl

theorem trun_take_zero (P : List TI) (x : WaveState cfg × Bytes) : trun (P.take 0) x = x := rfl

/-- The accesses of instruction `j` are among the accesses of the list. -/
theorem mem_progAccesses (P : List TI) : ∀ (x : WaveState cfg × Bytes) (j : Nat)
    (hj : j < P.length), ∀ a ∈ tiAccesses P[j] (trun (P.take j) x).1, a ∈ progAccesses P x := by
  induction P with
  | nil => intro x j hj; simp at hj
  | cons i P ih =>
    intro x j hj a ha
    obtain ⟨s, M⟩ := x
    show a ∈ tiAccesses i s ++ progAccesses P (i.wave s M, i.mem s M)
    rw [List.mem_append]
    cases j with
    | zero =>
      left
      rw [trun_take_zero] at ha
      exact ha
    | succ j =>
      right
      rw [trun_take_succ, List.getElem_cons_succ] at ha
      exact ih _ j (by simp at hj; omega) a ha

/-! ## The machine states of the instructions -/

/-- **The machine passes through the states of the instructions.** From the run invariant at word
`k`, a list whose facts cover the code from `k` and whose run-time requirements hold: for every
`j ≤ P.length` the machine reaches, by `next` steps, a state with the run invariant for the wave
and bytes of `trun` on the first `j` instructions, at the PC of word `k + wordOff P j`. -/
theorem trun_steps {inp : Inputs} (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout}
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63) :
    ∀ (P : List TI) (k : Nat) (st : Isa.cdna5.State cfg) (s : WaveState cfg) (M : Bytes),
      BodyFacts b code k P → MInv inp b code w0 L st s M →
      s.pc = b + BitVec.ofNat 64 (4 * k) → TPre w0 L P (s, M) →
      ∀ j ≤ P.length, ∃ u n, StepsN (nextRel (mstep cfg Table.forms5 inp)) n st u ∧
        MInv inp b code w0 L u (trun (P.take j) (s, M)).1 (trun (P.take j) (s, M)).2 ∧
        (trun (P.take j) (s, M)).1.pc = b + BitVec.ofNat 64 (4 * (k + wordOff P j))
  | _, _, st, _, _, _, hJ, hpc, _, 0, _ => ⟨st, 0, .refl _, hJ,
      by rw [trun_take_zero, wordOff_zero, Nat.add_zero]; exact hpc⟩
  | [], _, _, _, _, _, _, _, _, _ + 1, hj => absurd hj (by simp)
  | i :: P, k, st, s, M, .cons hI hP, hJ, hpc, ⟨hpre, hT⟩, j + 1, hj => by
    obtain ⟨-, u1, h1, hJ1, hpc1⟩ := minv_ti hrel hroom hI hpre hJ hpc
    obtain ⟨u, n, hn, hJu, hpcu⟩ :=
      trun_steps hrel hroom P (k + i.size) u1 _ _ hP hJ1 hpc1 hT j (by simp at hj; omega)
    refine ⟨u, n + 1, .cons (show mstep cfg Table.forms5 inp st = .next u1 from h1) hn, ?_, ?_⟩
    · rw [trun_take_succ]; exact hJu
    · rw [trun_take_succ, hpcu, wordOff_succ, Nat.add_assoc]

/-! ## The elementwise kernels -/

section Entry

variable {sp : EWSpec} {body : Array (BitVec 32)}

/-- **Instruction `j` of `P` in the actual run** (`ew_tgt_trace_entry`): a state `u` reached
from the entry state `st` (code address `b`) by `next` steps, whose wave (with the clocks of
`inp`) and bytes are those of `trun` on the first `j` instructions from the body's entry, at the
PC of the word of instruction `j`, where the decoded instruction is `P[j]`, and whose accesses
are all `Permitted`. -/
def InstrAtE (body : Array (BitVec 32)) (b : Nat) (st : Isa.cdna5.State cfg) (P : List TI)
    (sp : EWSpec) (bases : Nat → Nat) (inp : Inputs) (j : Nat) (hj : j < P.length) : Prop :=
  ∃ u n,
    StepsN (nextRel (mstep cfg Table.forms5 inp)) n st u ∧
    withClocks inp u.cu.cursor u.slot.wave =
      (trun (P.take j) (bodyEntryE st inp)).1 ∧
    u.cu.mem.vm.mem.get = (trun (P.take j) (bodyEntryE st inp)).2 ∧
    (trun (P.take j) (bodyEntryE st inp)).1.pc =
      ewBodyBase (BitVec.ofNat 64 b) +
        BitVec.ofNat 64 (4 * wordOff P j) ∧
    TI.Ok (ewBodyBase (BitVec.ofNat 64 b)) body (wordOff P j) P[j] ∧
    ∀ a ∈ tiAccesses P[j] (trun (P.take j) (bodyEntryE st inp)).1,
      Permitted sp.params bases sp.out a

set_option maxHeartbeats 1000000 in
/-- **The accesses of each instruction of the actual run are permitted** (module docstring). -/
theorem ew_tgt_trace_entry {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) {bufs : Nat → Fin 32 → BitVec 32}
    {args : Nat → BitVec 32} {b : Nat} {st : Isa.cdna5.State cfg}
    (hE : AbiEntry (ewText body) sp.params bases bufs args b st) {inp : Inputs}
    (hrel : NoExternalReleases inp) :
    ∀ j (hj : j < r.prog.length), ∃ u n,
      StepsN (nextRel (mstep cfg Table.forms5 inp)) n st u ∧
      withClocks inp u.cu.cursor u.slot.wave =
        (trun (r.prog.take j) (bodyEntryE st inp)).1 ∧
      u.cu.mem.vm.mem.get = (trun (r.prog.take j) (bodyEntryE st inp)).2 ∧
      (trun (r.prog.take j) (bodyEntryE st inp)).1.pc =
        ewBodyBase (BitVec.ofNat 64 b) +
          BitVec.ofNat 64 (4 * wordOff r.prog j) ∧
      TI.Ok (ewBodyBase (BitVec.ofNat 64 b)) body (wordOff r.prog j)
        r.prog[j] ∧
      ∀ a ∈ tiAccesses r.prog[j] (trun (r.prog.take j) (bodyEntryE st inp)).1,
        Permitted sp.params bases sp.out a := by
  intro j hj
  obtain ⟨hsz, A, hA, hAout, hkm, hld⟩ := tgtAnalyze_spec htgt
  let M := st.cu.mem.vm.mem.get
  have hJ := abiEntry_minv hE inp
  obtain ⟨t, ht, -, -, -, -, hJt⟩ := RjLLVM.Fill.prologue_reach hrel (fun _ => True) hJ hE.pc
  obtain ⟨n0, hn0⟩ := ht
  obtain ⟨k0, hk0⟩ := steps_of_run_exit hn0
  have hk0' : StepsN (nextRel (mstep cfg Table.forms5 inp)) k0 st t := hk0
  have hJ' := hJt _ _ (abiEntry_body hE)
  -- the body's requirements on the entry layout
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
  obtain ⟨hT, -⟩ := run_sound (L := st.cu.mem.vm.layout) hex r.prog hA (rel_init sp.params M hv) hB
  have hroom : (({} : WaitCounters).kmcnt.toNat < 30 ∧ ({} : WaitCounters).lgkmcnt.toNat < 62 ∧
      ({} : WaitCounters).vmcnt.toNat < 63 ∧ ({} : WaitCounters).vscnt.toNat < 63) := by decide
  have hpc0 : s0.pc = ewBodyBase (BitVec.ofNat 64 b) + BitVec.ofNat 64 (4 * 0) := by
    show (RjLLVM.Fill.prologueWave _).pc = _
    rw [RjLLVM.Fill.prologueWave_pc, BitVec.add_zero]
    exact congrArg (· + BitVec.ofNat 64 (4 * RjLLVM.Fill.prologueCode.size)) hE.pc
  obtain ⟨u, n, hn, hJu, hpcu⟩ :=
    trun_steps hrel hroom r.prog 0 t s0 M (hfacts _) hJ' hpc0 hT j (Nat.le_of_lt hj)
  refine ⟨u, k0 + n, stepsN_append hk0' hn, hJu.wave, hJu.mem, by simpa using hpcu, ?_, ?_⟩
  · simpa using bodyFacts_get (hfacts (ewBodyBase (BitVec.ofNat 64 b))) j hj
  · intro a ha
    exact ew_tgt_access_entry htgt hkr hloads hout hptr hc hE inp (fun _ => true) (by intros; rfl) a
      (mem_progAccesses r.prog _ j hj a ha)

end Entry

section EW

variable {B : ByteArray} {name : String} {sp : EWSpec} {body : Array (BitVec 32)}

/-- **Instruction `j` of `P` in the actual run from the launched state** (`InstrAtE` at the
launched state and the entry address). -/
abbrev InstrAt (F : ObjFacts B name sp.params body) (P : List TI) (i : EWIn) (inp : Inputs)
    (j : Nat) (hj : j < P.length) : Prop :=
  InstrAtE body (ewCodeBase + F.entryVaddr) (stR F i.bases i.bufs i.args) P sp i.bases inp j hj

/-- **The accesses of each instruction of the actual run are permitted** at the launched state
(`ew_tgt_trace_entry`). -/
theorem ew_tgt_trace (F : ObjFacts B name sp.params body) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∀ j (hj : j < r.prog.length), InstrAtE body (ewCodeBase + F.entryVaddr)
      (stR F bases bufs args) r.prog sp bases inp j hj :=
  ew_tgt_trace_entry htgt hfacts hkr hloads hout hptr hc (ew_launch_abiEntry F bufs args hc) hrel

end EW


end RjLLVM.Refinement.TV3
