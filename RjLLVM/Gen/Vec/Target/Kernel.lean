-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Check
import RjLLVM.Gen.Target

/-!
# The vector class, target side: the kernel run

* `vTgtAnalyze_spec`: the result of the analysis is the final abstract state of the run of the
  decoded body; its stores' footprints are a sublist of its accesses (`run_sub`).
* `vec_body_reach_log`: the body region, from the run invariant at its base to its exit, where
  the bytes are `stMem` of the stores and the log has the body's keys.
* `vec_kernel_log`: the prologue, the body and the end (`s_endpgm`), from the launch state to a
  unique halt.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjLLVM.Gen.Vec
open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.AccessLog (LogKey LogExt)
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.Fill (prologueWave EndPre endPre_of_minv waitCounters_eq_of_empty prologueWave_pc
  prologueWave_vgpr0 execOf_prologueWave kernAddr_prologueWave prologue_reach kernAddr)
open RjLLVM.Gen.Target (TI SV SVOk argPtr argPtr_prologueWave ewBodyBase ewEndBase
  prologue_reach_log end_reach_log)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## The result of the analysis -/

theorem vTgtAnalyze_spec {ps : List Param} {body : Array (BitVec 32)} {sp : VSpec}
    (h : vTgtAnalyze ps body = some sp) :
    body.size < 2 ^ 32 ∧ ∃ P A, vTgtDecode body = some P ∧ VAState.init.run ps P = some A ∧
      sp = { params := ps, accs := A.accs, stores := A.stores } ∧ A.kmax ≤ 4096 ∧
      sp.storesOk = true ∧ sp.leavesOk = true := by
  unfold vTgtAnalyze at h
  split at h
  case isFalse => simp at h
  rename_i hs
  refine ⟨hs, ?_⟩
  split at h
  case h_2 => simp at h
  rename_i P hP
  unfold vTgtRun at h
  split at h
  case h_2 => simp at h
  rename_i A hA
  dsimp only at h
  split at h
  case isFalse => simp at h
  rename_i hf
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  simp only [finalOk, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact ⟨P, A, hP, hA, rfl, hf.2, hf.1.1, hf.1.2⟩

/-- The shapes of one step: the accesses and the stores are kept, or one access is appended, or
one store and its footprint are appended. -/
theorem step_shape {ps : List Param} {i : VTI} {A A' : VAState} (h : A.step ps i = some A') :
    (A'.accs = A.accs ∧ A'.stores = A.stores) ∨ (∃ x, A'.accs = A.accs ++ [x] ∧ A'.stores = A.stores) ∨
      (∃ s : VStore, A'.accs = A.accs ++ [s.acc] ∧ A'.stores = A.stores ++ [s]) := by
  have hset : ∀ {B : VAState} {D : Nat} {e : VExpr} {B' : VAState}, B.setV D e = some B' →
      B'.accs = B.accs ∧ B'.stores = B.stores := fun h => by
    obtain ⟨-, -, rfl⟩ := setV_spec h; exact ⟨rfl, rfl⟩
  cases i with
  | ti i =>
    cases i with
    | sload cls n D cnt S off =>
      simp only [VAState.step] at h
      split at h
      · split at h
        · cases h; exact .inl ⟨rfl, rfl⟩
        · cases h
      · cases h
    | wait cls n imm =>
      simp only [VAState.step] at h
      split at h
      · cases h; exact .inl ⟨rfl, rfl⟩
      · cases h
    | nop cls n =>
      simp only [VAState.step, Option.some.injEq] at h
      subst h; exact .inl ⟨rfl, rfl⟩
    | vmov n D a =>
      simp only [VAState.step] at h
      obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
      exact .inl (hset h)
    | vbin op n D a c =>
      cases op with
      | bin o =>
        simp only [VAState.step] at h
        split at h
        · obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
          exact .inl (hset h)
        · cases h
      | dual x y DY aY cY =>
        simp only [VAState.step] at h
        split at h
        · split at h
          · obtain ⟨A1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨k1, a1⟩ := hset h1
            obtain ⟨k2, a2⟩ := hset h2
            exact .inl ⟨k2.trans k1, a2.trans a1⟩
          · cases h
        · cases h
      | un o => simp [VAState.step] at h
      | s o => simp [VAState.step] at h
    | smov _ _ => simp [VAState.step] at h
    | vtern _ _ _ _ _ _ => simp [VAState.step] at h
    | lload _ _ _ _ => simp [VAState.step] at h
    | lstore _ _ _ _ => simp [VAState.step] at h
    | bload _ _ _ _ _ => simp [VAState.step] at h
    | bstore _ _ _ _ _ => simp [VAState.step] at h
  | gload n D S V sz off =>
    simp only [VAState.step] at h
    split at h
    · obtain ⟨⟨p, st⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A1, hA1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inr (.inl ⟨_, rfl, (hset hA1).2⟩)
    · cases h
  | gstore n S V R sz off =>
    simp only [VAState.step] at h
    obtain ⟨⟨p, st⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hw
      cases h
      refine .inr (.inr ⟨⟨p, st, off, e⟩, ?_, rfl⟩)
      simp only [VStore.acc, VStore.size, hw]
      congr 4
      omega
    · cases h
  | pkmax n D a c =>
    simp only [VAState.step] at h
    split at h
    · split at h
      · exact .inl (hset h)
      · cases h
    · cases h
  | cvtu16 n D a =>
    simp only [VAState.step] at h
    obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact .inl (hset h)
    · cases h
  | cvtbyte N n D a =>
    simp only [VAState.step] at h
    obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact .inl (hset h)
    · cases h

/-- **The footprints of the stores are a sublist of the accesses.** -/
theorem run_sub {ps : List Param} : ∀ (P : List VTI) {A Af : VAState}, A.run ps P = some Af →
    (A.stores.map VStore.acc).Sublist A.accs → (Af.stores.map VStore.acc).Sublist Af.accs
  | [], A, Af, h, hs => by
    simp only [VAState.run, Option.some.injEq] at h
    subst h; exact hs
  | i :: P, A, Af, h, hs => by
    simp only [VAState.run] at h
    split at h
    · rename_i A' hA'
      refine run_sub P h ?_
      rcases step_shape hA' with ⟨h1, h2⟩ | ⟨x, h1, h2⟩ | ⟨s, h1, h2⟩
      · rw [h1, h2]; exact hs
      · rw [h1, h2]; exact hs.trans (List.sublist_append_left _ _)
      · rw [h1, h2, List.map_append]
        exact hs.append (List.Sublist.refl _)
    · cases h

/-! ## The entry relation -/

theorem vrel_init (ps : List Param) (M : Bytes) {s0 : WaveState cfg}
    (hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) :
    VRel ps M s0 VAState.init s0 M := by
  refine ⟨rfl, rfl, fun j => ?_, fun r e he => ?_, rfl⟩
  · simp only [VAState.init]
    by_cases h0 : j = 0
    · subst h0; rfl
    · by_cases h1 : j = 1
      · subst h1; rfl
      · simp only [h0, h1, ↓reduceIte, SVOk]
  · simp only [VAState.init] at he
    by_cases h0 : r = 0
    · subst h0
      simp only [↓reduceIte, Option.some.injEq] at he
      subst he
      refine ⟨rfl, fun l hl => ?_⟩
      rw [hv l hl]
      simp only [VExpr.eval, venv, ofNat_mod32]
    · simp [h0] at he

/-! ## The frame of the stores -/

theorem stMem_out {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {x : Nat} :
    ∀ (S : List VStore) (N : Bytes), (∀ st ∈ S, ∀ l < 32, (execOf s0).getLsbD l = true →
      ¬ (stAddrs ps M s0 st l ≤ x ∧ x < stAddrs ps M s0 st l + st.size)) →
      stMem ps M s0 S N x = N x
  | [], _, _ => rfl
  | st :: S, N, h => by
    show stMem ps M s0 S (stStep ps M s0 N st) x = N x
    rw [stMem_out S _ fun st' h' => h st' (List.mem_cons_of_mem _ h')]
    exact lstoreMem_out fun l hl hE => h st (List.mem_cons_self ..) l hl hE

/-! ## The body region -/

/-- **The body region of a vector kernel.** From the run invariant at the body's base `b`
(wave `s0`, bytes `M`, empty counters), with `v0[l] = l`, the 32 lanes in EXEC, the body MODE,
4096 readable kernarg bytes and every access of the analysis allowed, the region reaches its
exit `u` with the run invariant, where the bytes are those of the stores (`stMem`) and the log
has the keys of the body's run. -/
theorem vec_body_reach_log (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {sp : VSpec} {P : List VTI} (htgt : vTgtAnalyze ps body = some sp)
    (hP : vTgtDecode body = some P) {b : BitVec 64} (hfacts : VBodyFacts b body 0 P)
    {L : Layout} (Pr : Isa.cdna5.State cfg → Prop) {st : Isa.cdna5.State cfg}
    {s0 : WaveState cfg} {M : Bytes}
    (hJ : MInv inp b body {} L st s0 M) (hpc : s0.pc = b)
    (hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true)
    (hmode : s0.readCell .mode = bodyMode)
    (hload : AccessOk L ⟨.read, kernAddr s0, 4096⟩)
    (hacc : ∀ a ∈ sp.accs, ∀ l < 32,
      AccessOk L ⟨accKind a.kind, BitVec.ofNat 64 (accAddr ps M s0 a l), a.size⟩ ∧
        accAddr ps M s0 a l + a.size ≤ 2 ^ 64) :
    ∃ u w, Reach ((mregion b body.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b body.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b body {} L u w (stMem ps M s0 sp.stores M) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm (vprogKeys L.pageBytes P (s0, M)) := by
  obtain ⟨hs, P', A, hP', hA, hsp, hkm, -, -⟩ := vTgtAnalyze_spec htgt
  rw [hP] at hP'
  cases hP'
  have hB : VBnd ps L M s0 A :=
    ⟨RjLLVM.Gen.Target.accessOk_sub hload (d := 0) rfl (by omega),
      fun a ha => hacc a (by rw [hsp]; exact ha), hmode⟩
  obtain ⟨hT, hR⟩ := vrun_sound (L := L) hex P hA (vrel_init ps M hv) hB
  have hroom : (({} : WaitCounters).kmcnt.toNat < 30 ∧ ({} : WaitCounters).lgkmcnt.toNat < 62 ∧
      ({} : WaitCounters).vmcnt.toNat < 63 ∧ ({} : WaitCounters).vscnt.toNat < 63) := by decide
  have hpc0 : s0.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  obtain ⟨u, hu, hJu, hl⟩ := vtrun_reach_log hrel hs hroom Pr P 0 st s0 M hfacts hJ hpc0 hT
  have e : (vtrun P (s0, M)).2 = stMem ps M s0 sp.stores M := by rw [hsp]; exact hR.mem
  exact ⟨u, _, hu, e ▸ hJu, hl⟩

/-! ## The kernel run -/

theorem venv_prologueWave (ps : List Param) (M : Bytes) (s : WaveState cfg) :
    venv ps M (prologueWave s) = venv ps M s := by
  funext l
  simp only [venv, argPtr_prologueWave, kernAddr_prologueWave]

theorem stMem_prologueWave (ps : List Param) (M : Bytes) (s : WaveState cfg) (S : List VStore)
    (N : Bytes) : stMem ps M (prologueWave s) S N = stMem ps M s S N := by
  have e1 : stAddrs ps M (prologueWave s) = stAddrs ps M s := by
    funext st' l; simp only [stAddrs, argPtr_prologueWave]
  have e2 : stBytes ps M (prologueWave s) = stBytes ps M s := by
    funext st' l j; simp only [stBytes, venv_prologueWave]
  have e : stStep ps M (prologueWave s) = stStep ps M s := by
    funext N' st'
    simp only [stStep, e1, e2, execOf_prologueWave]
  simp only [stMem, e]

theorem accAddr_prologueWave (ps : List Param) (M : Bytes) (s : WaveState cfg) (a : VAcc)
    (l : Nat) : accAddr ps M (prologueWave s) a l = accAddr ps M s a l := by
  simp only [accAddr, argPtr_prologueWave]

/-- The stores write only bytes of write accesses. -/
theorem stMem_frame_acc {ps : List Param} {L : Layout} {M : Bytes} {s0 : WaveState cfg}
    {sp : VSpec} (hsub : (sp.stores.map VStore.acc).Sublist sp.accs)
    (hacc : ∀ a ∈ sp.accs, ∀ l < 32,
      AccessOk L ⟨accKind a.kind, BitVec.ofNat 64 (accAddr ps M s0 a l), a.size⟩ ∧
        accAddr ps M s0 a l + a.size ≤ 2 ^ 64)
    {x : Nat} (hx : ∀ y, DataOk L .write y → y ≠ x) (N : Bytes) :
    stMem ps M s0 sp.stores N x = N x := by
  refine stMem_out _ N fun st hst l hl _ hc => ?_
  have hm : st.acc ∈ sp.accs := hsub.subset (List.mem_map_of_mem hst)
  obtain ⟨hok, hfit⟩ := hacc st.acc hm l hl
  have e : accAddr ps M s0 st.acc l = stAddrs ps M s0 st l := rfl
  have es : st.acc.size = st.size := rfl
  have ek : st.acc.kind = .write := rfl
  rw [e, es] at hfit
  rw [e, es, ek] at hok
  have hd := hok.2 (x - stAddrs ps M s0 st l) (by dsimp only; omega)
  dsimp only at hd
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' hc.1] at hd
  exact hx _ hd rfl

/-- **A vector kernel, from the launch state to the halt.** For a body that `vTgtAnalyze`
accepts (`sp`), decoded as `P` with its facts, between the prologue and the end of `fill_i32`:
from a state `st` at the kernel entry `b` that meets the run invariant of the prologue (wave `s`
with MODE `0xF0`, bytes `M`, counters `w0` all zero, layout `L`), with the body and end code
loaded, `v0[l] = l`, the 32 lanes in EXEC, 4096 readable kernarg bytes and every access of the
analysis allowed, the machine run with no exit test halts in `v`, its only finished outcome; the
bytes at the halt are those of the stores (`stMem`), and the log at the halt is the entry log
followed by entries with the body's keys. -/
theorem vec_kernel_log (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {sp : VSpec} {P : List VTI} {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b RjLLVM.Fill.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (ewBodyBase b) body st) (hle : Loaded (ewEndBase b body) RjLLVM.Fill.endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true) (hm : s.mode = 0xF0#32)
    (htgt : vTgtAnalyze ps body = some sp) (hP : vTgtDecode body = some P)
    (hfacts : ∀ b, VBodyFacts b body 0 P)
    (hload : AccessOk L ⟨.read, kernAddr s, 4096⟩)
    (hacc : ∀ a ∈ sp.accs, ∀ l < 32,
      AccessOk L ⟨accKind a.kind, BitVec.ofNat 64 (accAddr ps M s a l), a.size⟩ ∧
        accAddr ps M s a l + a.size ≤ 2 ^ 64) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      v.cu.mem.vm.mem.get = stMem ps M s sp.stores M ∧
      LogExt st.cu.mem.vm v.cu.mem.vm (vprogKeys L.pageBytes P (prologueWave s, M)) := by
  have hw : w0 = {} := waitCounters_eq_of_empty hw0
  subst hw
  obtain ⟨-, P', A, hP', hA, hsp, -, -, -⟩ := vTgtAnalyze_spec htgt
  rw [hP] at hP'
  cases hP'
  have hsub : (sp.stores.map VStore.acc).Sublist sp.accs := by
    rw [hsp]; exact run_sub P hA (List.nil_sublist _)
  have hpc' : (prologueWave s).pc = ewBodyBase b := by rw [prologueWave_pc, hpc]
  have hload' : AccessOk L ⟨.read, kernAddr (prologueWave s), 4096⟩ := by
    rw [kernAddr_prologueWave]; exact hload
  have hv' : ∀ l < 32, (prologueWave s).readCell (.vgpr 0 l) = BitVec.ofNat 32 l := fun l hl => by
    rw [prologueWave_vgpr0]; exact hv l hl
  have hex' : ∀ l < 32, (execOf (prologueWave s)).getLsbD l = true := fun l hl => by
    rw [execOf_prologueWave]; exact hex l hl
  have hmode' : (prologueWave s).readCell .mode = bodyMode := by
    show (prologueWave s).mode = _
    rw [RjLLVM.Fill.prologueWave_mode_of_ready hJ.ready, hm]
    decide
  have hacc' : ∀ a ∈ sp.accs, ∀ l < 32,
      AccessOk L ⟨accKind a.kind, BitVec.ofNat 64 (accAddr ps M (prologueWave s) a l), a.size⟩ ∧
        accAddr ps M (prologueWave s) a l + a.size ≤ 2 ^ 64 := fun a ha l hl => by
    rw [accAddr_prologueWave]; exact hacc a ha l hl
  -- the prologue
  obtain ⟨t, ht, -, -, -, -, hJt⟩ := prologue_reach hrel Pr hJ hpc
  obtain ⟨t', ht', hlt⟩ := prologue_reach_log hrel Pr hJ hpc
  have e : Outcome.exit t = Outcome.exit t' := Reach.det ht ht' trivial trivial
  injection e with e
  subst e
  have hJ' := hJt _ _ hlb
  -- the body
  obtain ⟨u, w, hu, hJu, hlu⟩ :=
    vec_body_reach_log hrel htgt hP (hfacts _) Pb hJ' hpc' hv' hex' hmode' hload' hacc'
  have hE : EndPre (ewEndBase b body) u := by
    refine endPre_of_minv hJu rfl (loaded_of_code_bytes hle ?_ ?_)
    · rw [hJu.layout, hJ.layout]
    · intro x hx
      rw [hJ.layout] at hx
      rw [hJu.mem, stMem_frame_acc hsub hacc' (fun y hy hyx => by
        subst hyx; rw [hy.2] at hx; cases hx) M, hJ.mem]
  have hpcu : u.slot.wave.pc = ewEndBase b body := mregion_exit_pc hu
  -- the end
  obtain ⟨v, hv1, -, hvm, -, -⟩ := RjLLVM.Fill.end_reach hrel Pe hE hpcu
  obtain ⟨v', hv1', hlv⟩ := end_reach_log hrel Pe hE hpcu
  have e2 : Outcome.halt v = Outcome.halt v' := Reach.det hv1 hv1' trivial trivial
  injection e2 with e2
  subst e2
  rw [mregion_sys] at ht hu hv1
  have hvn : Reach (mstep cfg Table.forms5 inp) noExit u (.halt v) :=
    reach_noexit_of_not_exit hv1 (fun _ h => by cases h)
  have hrun : Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) :=
    reach_noexit_seq ht (reach_noexit_seq hu hvn)
  refine ⟨v, hrun, fun o ho hd => noexit_unique ho hrun hd trivial, ?_, ?_⟩
  · rw [hvm, hJu.mem, stMem_prologueWave]
  · exact (hlt.trans (hlu.trans hlv)).keys (by simp)

end RjLLVM.Gen.Vec.Target
