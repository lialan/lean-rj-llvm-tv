-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.TgtLog
import RjLLVM.Gen.CFG.Target

/-!
# The machine's access log of the kernels with control flow

`RjLLVM.Refinement.TgtLog` checks the machine's access log (`Vm.log`) of the straight-line
bodies (`tgtAnalyze`). This module checks it for the bodies with EXEC masks and
`s_cbranch_execz` that `RjLLVM.Gen.CFG.Target.cfTgtAnalyze` accepts.

* `minv_e_log`, `minv_brt_log`: the EXEC-writing step and the branch step append no log entry
  (`machine_step_alu`).
* `crun_reach_log`: the run of the body region (`crun_reach`) appends entries whose keys each
  satisfy a predicate `Perm`, when every straight-line instruction whose run-time requirement
  `TI.Pre` holds on a second layout `Lp` has only `Perm` keys. The abstract state's accesses are
  allowed on the machine layout `L` and on `Lp` (`CBnd`); `stepTI_sound` gives `TI.Pre` on both
  at the actual wave. The items a taken branch skips are not executed and append nothing.
* `cf_kernel_ids_log`: the prologue, the body and `s_endpgm`, from the launch state to the halt.
* `cf_log_permitted_entry`: with `Lp := permLayout`, every entry is `EntryPermitted`
  (`ti_keys_permitted`: `keys_cover` of one instruction and `permitted_of_accessOk`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.CFG.Target.Log

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (kernAddr prologueWave EndPre endPre_of_minv waitCounters_eq_of_empty
  prologueWave_pc prologueWave_vgpr0 execOf_prologueWave kernAddr_prologueWave prologue_reach)
open RjLLVM.Gen.Target (TI argPtr ewBodyBase ewEndBase argPtr_prologueWave prologue_reach_log
  end_reach_log)
open RjIsa.Operand (Write)
open RjIsa.Verify.AccessLog (LogKey LogExt)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## The steps with the log -/

/-- `minv_e` with the log: an EXEC-writing step appends no log entry. -/
theorem minv_e_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n : Nat} {W : WaveState cfg → List Write}
    (hI : InstOkE b code k n W) (hwm : ∀ l < 32, s.vgprWriteMaskView.getLsbD l = true)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (W s) n) M ∧
      LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  obtain ⟨hpw, h32, hst⟩ := hI.2 s hJ.ready hpc
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ :=
    RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst hJ.wave hJ.ready.iss hJ.idle hJ.loaded
  exact ⟨u, h1, ⟨h2, by rw [h6]; exact hJ.mem, ready_postE n hJ.ready hpw hwm h32,
    by rw [RjIsa.Logic.Cdna5.Auto.wait_issuePost]; exact hJ.wait, h3, h4,
    fun j => by rw [h7]; exact hJ.script j, by rw [h5]; exact hJ.layout⟩, hlg⟩

/-- `minv_brt` with the log: a branch step appends no log entry. -/
theorem minv_brt_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k n j t : Nat}
    (hB : BrOkT b code k n j t) (hJ : MInv inp b code w0 L st s M)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (brPost s n j) M ∧
      LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  have hst := hB.2.2 s hJ.ready hpc
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ :=
    RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst hJ.wave hJ.ready.iss hJ.idle hJ.loaded
  exact ⟨u, h1, ⟨h2, by rw [h6]; exact hJ.mem, ready_brPost n j hJ.ready,
    by rw [wait_brPost]; exact hJ.wait, h3, h4, fun j => by rw [h7]; exact hJ.script j,
    by rw [h5]; exact hJ.layout⟩, hlg⟩

/-! ## The body run with the log -/

/-- **The log of the body run with control flow** (`crun_reach` with the log). The run of the
region from `st` reaches its exit `u`, and the log of `u` is the log of `st` followed by entries
whose keys each satisfy `Perm`. Hypothesis `hperm`: the keys of a straight-line instruction
whose run-time requirement holds on the layout `Lp` satisfy `Perm`. The accesses of `Af` are
allowed on the machine layout `L` and on `Lp`. -/
theorem crun_reach_log (hrel : ∀ k, inp.releases k = []) {ps : List Param} {M : Bytes}
    {s0 : WaveState cfg} {b : BitVec 64} {code : Array (BitVec 32)} {L Lp : Layout}
    (hs : code.size < 2 ^ 32) (Pr : Isa.cdna5.State cfg → Prop) (Perm : LogKey → Prop)
    (hperm : ∀ (i : TI) (t : WaveState cfg), i.Pre {} Lp t →
      ∀ x ∈ i.keys L.pageBytes t, Perm x) :
    ∀ (fuel : Nat) (P : List CI) (k : Nat) (A Af : CState) (st : Isa.cdna5.State cfg)
      (t : WaveState cfg) (Mt : Bytes), P.length ≤ fuel →
      CFacts b code k P → A.run ps k P = some Af → MInv inp b code {} L st t Mt →
      t.pc = b + BitVec.ofNat 64 (4 * k) → CRel ps M s0 A t Mt → CBnd ps L M s0 Af →
      CBnd ps Lp M s0 Af →
      ∃ u ks, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
          ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
        LogExt st.cu.mem.vm u.cu.mem.vm ks ∧ ∀ x ∈ ks, Perm x
  | _, [], k, A, Af, st, t, Mt, _, hP, h, hJ, hpc, _, _, _ => by
    cases hP
    exact ⟨st, [], reach_end hJ hpc hs, LogExt.refl _, fun _ h => by cases h⟩
  | 0, _ :: _, _, _, _, _, _, _, hf, _, _, _, _, _, _, _ => by simp at hf
  | fuel + 1, i :: P, k, A, Af, st, t, Mt, hf, hP, h, hJ, hpc, hR, hB, hBp => by
    have hlen : P.length ≤ fuel := by simpa using hf
    cases hP with
    | cons hI hP =>
    simp only [CState.run] at h
    split at h
    · rename_i A' hA'
      have hB' : CBnd ps L M s0 A' := hB.of_le (run_le P h)
      have hBp' : CBnd ps Lp M s0 A' := hBp.of_le (run_le P h)
      cases i with
      | ti i =>
        obtain ⟨hpre, hR'⟩ := stepTI_sound hA' hR hB'
        obtain ⟨hpreP, -⟩ := stepTI_sound hA' hR hBp'
        obtain ⟨hk, u, h1, hJ', hpc', hl⟩ := RjLLVM.Gen.Target.minv_ti_log hrel room0 hI hpre hJ hpc
        obtain ⟨v, ks, hv, hlv, hks⟩ :=
          crun_reach_log hrel hs Pr Perm hperm fuel P _ A' Af u _ _ hlen hP h hJ' hpc' hR' hB hBp
        refine ⟨v, _ ++ ks, reach_step hJ hpc hk hs h1 hv, hl.trans hlv, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hperm i t hpreP x hx
        · exact hks x hx
      | smask op n D a c =>
        obtain ⟨hD, hR'⟩ := stepSM_sound hA' hR
        obtain ⟨u, h1, hJ', hl⟩ := minv_alu_log hrel hI rfl hJ hpc
        obtain ⟨v, ks, hv, hlv, hks⟩ := crun_reach_log hrel hs Pr Perm hperm fuel P _ A' Af u _ _
          hlen hP h hJ' (pc_postW b _ n none hpc) hR' hB hBp
        exact ⟨v, ks, reach_step hJ hpc hI.1 hs h1 hv, (hl.trans hlv).keys (List.nil_append _),
          hks⟩
      | vcmp p n D a c =>
        have hR' := stepVcmp_sound hA' hR
        obtain ⟨u, h1, hJ', hl⟩ := minv_alu_log hrel hI rfl hJ hpc
        obtain ⟨v, ks, hv, hlv, hks⟩ := crun_reach_log hrel hs Pr Perm hperm fuel P _ A' Af u _ _
          hlen hP h hJ' (pc_postW b _ n none hpc) hR' hB hBp
        exact ⟨v, ks, reach_step hJ hpc hI.1 hs h1 hv, (hl.trans hlv).keys (List.nil_append _),
          hks⟩
      | cnd n r a c x =>
        have hR' := stepCnd_sound hA' hR
        obtain ⟨u, h1, hJ', hl⟩ := minv_alu_log hrel hI rfl hJ hpc
        obtain ⟨v, ks, hv, hlv, hks⟩ := crun_reach_log hrel hs Pr Perm hperm fuel P _ A' Af u _ _
          hlen hP h hJ' (pc_postW b _ n none hpc) hR' hB hBp
        exact ⟨v, ks, reach_step hJ hpc hI.1 hs h1 hv, (hl.trans hlv).keys (List.nil_append _),
          hks⟩
      | xe n x =>
        have hR' := stepXE_sound hA' hR
        obtain ⟨u, h1, hJ', hl⟩ := minv_e_log hrel hI hR.wm hJ hpc
        obtain ⟨v, ks, hv, hlv, hks⟩ := crun_reach_log hrel hs Pr Perm hperm fuel P _ A' Af u _ _
          hlen hP h hJ' (post_pc b _ n hpc) hR' hB hBp
        exact ⟨v, ks, reach_step hJ hpc hI.1 hs h1 hv, (hl.trans hlv).keys (List.nil_append _),
          hks⟩
      | brz n j tg =>
        simp only [CState.step] at hA'
        split at hA'
        · rename_i hc
          split at hA'
          · rename_i Q R hQR
            split at hA'
            · rename_i hQ
              cases hA'
              obtain ⟨u, h1, hJ', hl⟩ := minv_brt_log hrel hI hJ hpc
              have hR1 := crel_brPost hR n j
              by_cases h0 : execOf t = 0
              · -- taken: the skipped items are not executed and append nothing
                obtain ⟨rfl, hsz⟩ := skipW_spec P j hQR
                obtain ⟨Am, hAm, hrest⟩ := run_append Q hQ h
                have hoff : ∀ l < 32, A.g.eval (RjLLVM.Gen.Target.tgtEnv ps M s0 l) = false :=
                  fun l hl => by rw [← hR.exec l hl, h0]; simp
                have hRm := run_inert Q hQ hAm hR1 hoff
                have hPR := cfacts_append Q hP
                have hpcT : (brPost t n j).pc = b + BitVec.ofNat 64 (4 * (k + n + sizeOf Q)) := by
                  rw [brPost_pc_taken hI hpc h0, hsz, hc.2]
                have hlen' : R.length ≤ fuel := by
                  simp only [List.length_append] at hlen; omega
                obtain ⟨v, ks, hv, hlv, hks⟩ := crun_reach_log hrel hs Pr Perm hperm fuel R _ Am
                  Af u _ _ hlen' hPR hrest hJ' hpcT hRm hB hBp
                exact ⟨v, ks, reach_step hJ hpc hI.1 hs h1 hv,
                  (hl.trans hlv).keys (List.nil_append _), hks⟩
              · have hpcN : (brPost t n j).pc = b + BitVec.ofNat 64 (4 * (k + n)) := by
                  rw [brPost_of_ne n j h0]; exact post_pc b _ n hpc
                obtain ⟨v, ks, hv, hlv, hks⟩ := crun_reach_log hrel hs Pr Perm hperm fuel P _ A
                  Af u _ _ hlen hP h hJ' hpcN hR1 hB hBp
                exact ⟨v, ks, reach_step hJ hpc hI.1 hs h1 hv,
                  (hl.trans hlv).keys (List.nil_append _), hks⟩
            · cases hA'
          · cases hA'
        · cases hA'
    · cases h

/-- **The body region's log** (`cf_body_reach` with the log): the region from the run invariant
at its base reaches its exit `u`, and the log of `u` is the log of `st` followed by entries whose
keys each satisfy `Perm`. The accesses of the result are allowed on `L` and on `Lp`. -/
theorem cf_body_reach_log (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {r : CTgtResult} (htgt : cfTgtAnalyze ps body = some r)
    {b : BitVec 64} (hfacts : CFacts b body 0 r.prog) {L Lp : Layout}
    (Pr : Isa.cdna5.State cfg → Prop) (Perm : LogKey → Prop)
    (hperm : ∀ (i : TI) (t : WaveState cfg), i.Pre {} Lp t →
      ∀ x ∈ i.keys L.pageBytes t, Perm x)
    {st : Isa.cdna5.State cfg} {s0 : WaveState cfg} {M : Bytes}
    (hJ : MInv inp b body {} L st s0 M) (hpc : s0.pc = b)
    (hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true)
    (hload : AccessOk L ⟨.read, kernAddr s0, r.kargRead⟩)
    (hin : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s0 k, 128⟩)
    (hout : AccessOk L ⟨.write, argPtr ps M s0 r.out, 128⟩)
    (hloadP : AccessOk Lp ⟨.read, kernAddr s0, r.kargRead⟩)
    (hinP : ∀ k ∈ r.loads, AccessOk Lp ⟨.read, argPtr ps M s0 k, 128⟩)
    (houtP : AccessOk Lp ⟨.write, argPtr ps M s0 r.out, 128⟩) :
    ∃ u ks, Reach ((mregion b body.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b body.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm ks ∧ ∀ x ∈ ks, Perm x := by
  obtain ⟨hs, A, hA, hout', hkm, hld⟩ := cfTgtAnalyze_spec htgt
  have hB : CBnd ps L M s0 A :=
    ⟨by rw [hkm]; exact hload, fun p hp => hin p (hld ▸ hp), fun p e he => by
      rw [hout', Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hout⟩
  have hBp : CBnd ps Lp M s0 A :=
    ⟨by rw [hkm]; exact hloadP, fun p hp => hinP p (hld ▸ hp), fun p e he => by
      rw [hout', Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact houtP⟩
  have hpc0 : s0.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  exact crun_reach_log hrel hs Pr Perm hperm r.prog.length r.prog 0 _ A st s0 M
    (Nat.le_refl _) hfacts hA hJ hpc0 (crel_init ps M hv hex hJ.ready) hB hBp

/-- **The kernel run's log with control flow, launch state to the halt** (`cf_kernel_ids` with
the log): the run halts in `v`, and the log of `v` is the log of `st` followed by entries whose
keys each satisfy `Perm`; the faults are those of `st`. -/
theorem cf_kernel_ids_log (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {r : CTgtResult} {b : BitVec 64} {w0 : WaitCounters}
    {L Lp : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop) (Perm : LogKey → Prop)
    (hperm : ∀ (i : TI) (t : WaveState cfg), i.Pre {} Lp t →
      ∀ x ∈ i.keys L.pageBytes t, Perm x)
    (hJ : MInv inp b RjLLVM.Fill.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (ewBodyBase b) body st) (hle : Loaded (ewEndBase b body) RjLLVM.Fill.endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (htgt : cfTgtAnalyze ps body = some r) (hfacts : ∀ b, CFacts b body 0 r.prog)
    (hload : AccessOk L ⟨.read, kernAddr s, r.kargRead⟩)
    (hin : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s k, 128⟩)
    (hout : AccessOk L ⟨.write, argPtr ps M s r.out, 128⟩)
    (hloadP : AccessOk Lp ⟨.read, kernAddr s, r.kargRead⟩)
    (hinP : ∀ k ∈ r.loads, AccessOk Lp ⟨.read, argPtr ps M s k, 128⟩)
    (houtP : AccessOk Lp ⟨.write, argPtr ps M s r.out, 128⟩) :
    ∃ v ks, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      LogExt st.cu.mem.vm v.cu.mem.vm ks ∧ ∀ x ∈ ks, Perm x := by
  have hw : w0 = {} := waitCounters_eq_of_empty hw0
  subst hw
  have hpc' : (prologueWave s).pc = ewBodyBase b := by rw [prologueWave_pc, hpc]
  have hv' : ∀ l < 32, (prologueWave s).readCell (.vgpr 0 l) = BitVec.ofNat 32 l := fun l hl => by
    rw [prologueWave_vgpr0]; exact hv l hl
  have hex' : ∀ l < 32, (execOf (prologueWave s)).getLsbD l = true := fun l hl => by
    rw [execOf_prologueWave]; exact hex l hl
  have hload' : AccessOk L ⟨.read, kernAddr (prologueWave s), r.kargRead⟩ := by
    rw [kernAddr_prologueWave]; exact hload
  have hin' : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M (prologueWave s) k, 128⟩ :=
    fun k hk => by rw [argPtr_prologueWave]; exact hin k hk
  have hout' : AccessOk L ⟨.write, argPtr ps M (prologueWave s) r.out, 128⟩ := by
    rw [argPtr_prologueWave]; exact hout
  have hloadP' : AccessOk Lp ⟨.read, kernAddr (prologueWave s), r.kargRead⟩ := by
    rw [kernAddr_prologueWave]; exact hloadP
  have hinP' : ∀ k ∈ r.loads, AccessOk Lp ⟨.read, argPtr ps M (prologueWave s) k, 128⟩ :=
    fun k hk => by rw [argPtr_prologueWave]; exact hinP k hk
  have houtP' : AccessOk Lp ⟨.write, argPtr ps M (prologueWave s) r.out, 128⟩ := by
    rw [argPtr_prologueWave]; exact houtP
  have hcode : ∀ x, L.isCode x = true →
      x < (argPtr ps M s r.out).toNat ∨ (argPtr ps M s r.out).toNat + 128 ≤ x := by
    intro x hx
    by_cases h1 : x < (argPtr ps M s r.out).toNat
    · exact .inl h1
    by_cases h2 : (argPtr ps M s r.out).toNat + 128 ≤ x
    · exact .inr h2
    exfalso
    have hd := (hout.2 (x - (argPtr ps M s r.out).toNat) (show _ < 128 by omega)).2
    rw [show (argPtr ps M s r.out).toNat + (x - (argPtr ps M s r.out).toNat) = x by omega, hx]
      at hd
    cases hd
  -- the prologue
  obtain ⟨t, ht, -, -, -, -, hJt⟩ := prologue_reach hrel Pr hJ hpc
  obtain ⟨t', ht', hlt⟩ := prologue_reach_log hrel Pr hJ hpc
  have e : Outcome.exit t = Outcome.exit t' := Reach.det ht ht' trivial trivial
  injection e with e
  subst e
  have hJ' := hJt _ _ hlb
  -- the body
  obtain ⟨u, w, Mt, hu, hJu, -, hframe⟩ :=
    cf_body_reach hrel htgt (hfacts _) Pb hJ' hpc' hv' hex' hload' hin' hout'
  obtain ⟨u', ks, hu', hlu, hks⟩ := cf_body_reach_log hrel htgt (hfacts _) Pb Perm hperm hJ' hpc'
    hv' hex' hload' hin' hout' hloadP' hinP' houtP'
  have e' : Outcome.exit u = Outcome.exit u' := Reach.det hu hu' trivial trivial
  injection e' with e'
  subst e'
  have hE : EndPre (ewEndBase b body) u := by
    refine endPre_of_minv hJu rfl (loaded_of_code_bytes hle ?_ ?_)
    · rw [hJu.layout, hJ.layout]
    · intro x hx
      rw [hJ.layout] at hx
      rw [hJu.mem, hframe x (by rw [argPtr_prologueWave]; exact hcode x hx), hJ.mem]
  have hpcu : u.slot.wave.pc = ewEndBase b body := mregion_exit_pc hu
  -- the end
  obtain ⟨v, hv, hlv⟩ := end_reach_log hrel Pe hE hpcu
  rw [mregion_sys] at ht hu hv
  have hvn : Reach (mstep cfg Table.forms5 inp) noExit u (.halt v) :=
    reach_noexit_of_not_exit hv (fun _ h => by cases h)
  refine ⟨v, ks, reach_noexit_seq ht (reach_noexit_seq hu hvn), ?_, hks⟩
  exact (hlt.trans (hlu.trans hlv)).keys (by simp)

end RjLLVM.Gen.CFG.Target.Log

namespace RjLLVM.Refinement.TV3

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.MemLift (AccessOk DataAccess Bytes MInv)
open RjIsa.Logic.Cdna5.Lift (mstep noExit noexit_unique)
open RjIsa.Verify.AccessLog (LogKey LogExt key)
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.Gen RjLLVM.Gen.Target
open RjLLVM.Gen.CFG.Target (CTgtResult cfTgtAnalyze CFacts)
open RjLLVM.Gen.CFG.Target.Log (cf_kernel_ids_log)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- **The log keys of one instruction are permitted** when its run-time requirement holds on
`permLayout` (`keys_cover` of the one-instruction list). -/
theorem ti_keys_permitted {ps : List Param} {bases : Nat → Nat} {out pb : Nat} {i : TI}
    {t : WaveState cfg} (h : i.Pre {} (permLayout ps bases out) t) :
    ∀ x ∈ i.keys pb t, EntryPermitted ps bases out x := by
  intro x hx
  refine entryPermitted_of_mem (P := [i]) (x := (t, fun _ => 0)) (pb := pb)
    (fun a ha => permitted_of_accessOk (accessOk_of_tpre [i] (t, fun _ => 0) ⟨h, trivial⟩ a ha))
    ?_
  rw [show progKeys pb [i] (t, fun _ => 0) = i.keys pb t ++ [] from rfl, List.append_nil]
  exact hx

section Entry

variable {sp : EWSpec} {body : Array (BitVec 32)}

set_option maxHeartbeats 1000000 in
/-- **Every entry the machine logs is permitted, for a body with control flow**
(`ew_log_permitted_entry` for `cfTgtAnalyze`). For a body that the control-flow target analysis
accepts (`r`), with the output of the source (`hout`) and loads only from pointer parameters
other than the output (`hloads`): for a machine state `st` that meets the entry assumption on an
input of the contract and every machine environment of the model, every run from `st` to a halt
`v` appends to the log only entries that are `EntryPermitted`, and reports no new fault. -/
theorem cf_log_permitted_entry {r : CTgtResult}
    (htgt : cfTgtAnalyze sp.params body = some r) (hfacts : ∀ b, CFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) {bufs : Nat → Fin 32 → BitVec 32}
    {args : Nat → BitVec 32} {b : Nat} {st : Isa.cdna5.State cfg}
    (hE : AbiEntry (ewText body) sp.params bases bufs args b st) {inp : Inputs}
    (hrel : NoExternalReleases inp) :
    ∀ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) →
      ∃ es : List Access,
        v.cu.mem.vm.log = st.cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = st.cu.mem.vm.faults ∧
        ∀ e ∈ es, EntryPermitted sp.params bases sp.out (key e) := by
  intro v hv
  -- the accesses on the machine layout
  have hacc : ∀ {k}, isPtrAt sp.params k = true → ∀ kind, (kind = .read ∨ kind = .write) →
      AccessOk st.cu.mem.vm.layout ⟨kind, argPtr sp.params st.cu.mem.vm.mem.get (s0E st inp) k,
        128⟩ := fun hk kind hkind => by
    rw [s0E_argPtr hc hE inp hk]
    exact abiEntry_bufAcc hc hE hk kind hkind
  -- the accesses on the contract layout `permLayout`
  have hnoK : ∀ x, ewKargAddr ≤ x → x < ewKargAddr + 4096 → ¬ WriteOk bases sp.out x := by
    intro x h1 h2 ⟨h3, h4⟩
    rcases hc.kernarg sp.out hptr with h | h <;> omega
  have hnoB : ∀ k, isPtrAt sp.params k = true → k ≠ sp.out → ∀ x, bases k ≤ x →
      x < bases k + 128 → ¬ WriteOk bases sp.out x := by
    intro k hk hko x h1 h2 ⟨h3, h4⟩
    rcases hc.sep k sp.out hk hptr hko with h | h <;> omega
  have hloadP : AccessOk (permLayout sp.params bases sp.out)
      ⟨.read, RjLLVM.Fill.kernAddr (s0E st inp), r.kargRead⟩ := by
    rw [s0E_kernAddr hE inp]
    refine ⟨by show ewKargAddr + r.kargRead ≤ _; simp only [ewKargAddr]; omega,
      fun j hj => ?_⟩
    have hj' : j < r.kargRead := hj
    show DataOk _ _ ((BitVec.ofNat 64 ewKargAddr).toNat + j)
    rw [show (BitVec.ofNat 64 ewKargAddr).toNat = ewKargAddr from rfl]
    exact dataOk_read (hnoK _ (by omega) (by omega)) List.mem_cons_self
      ⟨by simp, by simp only; omega⟩
  have hinP : ∀ k ∈ r.loads, AccessOk (permLayout sp.params bases sp.out)
      ⟨.read, argPtr sp.params st.cu.mem.vm.mem.get (s0E st inp) k, 128⟩ := by
    intro k hkl
    obtain ⟨hk, hko⟩ := hloads k hkl
    rw [s0E_argPtr hc hE inp hk]
    have hf := hc.fits k hk
    refine ⟨by simp only [toNat_ofNat_of_fits hf]; omega, fun j hj => ?_⟩
    simp only [toNat_ofNat_of_fits hf]
    refine dataOk_read (hnoB k hk hko _ (by omega) (by simp only at hj ⊢; omega))
      (r := ⟨bases k, 128, roPerm⟩) (List.mem_cons_of_mem _ ?_) ⟨by simp, by simp only at hj ⊢; omega⟩
    exact List.mem_filterMap.2 ⟨k, List.mem_range.2 (lt_of_isPtrAt hk), by simp [hk, hko]⟩
  have houtP : AccessOk (permLayout sp.params bases sp.out)
      ⟨.write, argPtr sp.params st.cu.mem.vm.mem.get (s0E st inp) r.out, 128⟩ := by
    rw [hout, s0E_argPtr hc hE inp hptr]
    have hf := hc.fits _ hptr
    refine ⟨by simp only [toNat_ofNat_of_fits hf]; omega, fun j hj => ?_⟩
    simp only [toNat_ofNat_of_fits hf]
    exact dataOk_write ⟨by omega, by simp only at hj; omega⟩
  -- the run to the halt
  obtain ⟨v', ks, hv', ⟨⟨es, hlog, hkeys⟩, hf, -⟩, hks⟩ :=
    cf_kernel_ids_log hrel (fun _ => True) (fun _ => True) (fun _ => True)
      (EntryPermitted sp.params bases sp.out) (fun _ _ h => ti_keys_permitted h)
      (abiEntry_minv hE inp) hE.pc (abiEntry_body hE) (abiEntry_end hE)
      (by decide) (fun l hl => by rw [s0E_readCell]; exact hE.v0 l hl)
      (fun l hl => by rw [s0E_exec hE]; revert l; decide) htgt hfacts
      (abiEntry_kargAcc hE inp hkr)
      (fun k hk => hacc (hloads k hk).1 .read (.inl rfl))
      (by rw [hout]; exact hacc hptr .write (.inr rfl))
      hloadP hinP houtP
  have e : Outcome.halt v = Outcome.halt v' := noexit_unique hv hv' trivial trivial
  injection e with e
  subst e
  refine ⟨es, hlog, hf, fun e he => hks _ ?_⟩
  rw [← hkeys]
  exact List.mem_map_of_mem he

end Entry

end RjLLVM.Refinement.TV3
