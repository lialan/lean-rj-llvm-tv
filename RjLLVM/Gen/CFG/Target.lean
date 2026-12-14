-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.SoundU
import RjLLVM.Gen.Target

/-!
# Control flow, target side: the kernel theorem

`cf_kernel_ids` is `RjLLVM.Gen.Target.ew_kernel_ids` for every body that `cfTgtAnalyze`
accepts: a body with EXEC masks and forward `s_cbranch_execz` branches, placed between the
prologue and the end of `fill_i32`. Its per-kernel hypotheses are `cfTgtAnalyze ps body = some r`
(closed by `decide +kernel`) and `∀ b, CFacts b body 0 r.prog` (the facts of the items). The
stored value of lane `l` is `r.val` (a `CExpr`) in the lane's environment.

* `cf_body_reach`: the body region, from the run invariant at its base to its exit
  (`crun_reach` from the entry relation `crel_init`);
* `cf_kernel_ids`: the prologue, the body, the end (`ew_kernel_reach`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes wordOf)
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (prologueWave dwordByte EndPre endPre_of_minv waitCounters_eq_of_empty
  prologueWave_pc prologueWave_vgpr0 execOf_prologueWave kernAddr_prologueWave kernAddr)
open RjLLVM.Gen.Target (SVOk argPtr tgtEnv ewBodyBase ewEndBase ew_kernel_reach
  argPtr_prologueWave tgtEnv_prologueWave)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

theorem cfTgtAnalyze_spec {ps : List Param} {body : Array (BitVec 32)} {r : CTgtResult}
    (h : cfTgtAnalyze ps body = some r) :
    body.size < 2 ^ 32 ∧ ∃ A, runAll ps r.prog (2 * body.size + 256) = some A ∧
      A.out = some (r.out, r.val) ∧
      A.kmax = r.kargRead ∧ A.loads = r.loads := by
  unfold cfTgtAnalyze at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    split at h
    · cases h
    · rename_i P _
      split at h
      · cases h
      · rename_i A hA
        split at h
        · rename_i p e ho
          cases h
          exact ⟨A, hA, ho, rfl, rfl⟩
        · cases h
  · cases h

/-- The entry relation: EXEC all 32 lanes, `v0` the lane id. -/
theorem crel_init (ps : List Param) (M : Bytes) {s0 : WaveState cfg}
    (hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) (hr : Ready s0) :
    CRel ps M s0 (tgtEnv ps M s0) CState.init s0 M := by
  refine ⟨fun l hl => ?_, fun l hl => hr.wm l (hex l hl), fun j _ => ?_, fun j _ b hb => ?_,
    fun r l hl v hv' => ?_, fun _ => rfl, (fun p e h => by cases h),
    fun b hb => by cases hb⟩
  · rw [hex l hl]; rfl
  · simp only [CState.init]
    by_cases h0 : j = 0
    · subst h0; rfl
    · by_cases h1 : j = 1
      · subst h1; rfl
      · simp only [h0, h1, ↓reduceIte, SVOkE]
  · simp [CState.init] at hb
  · simp only [CState.init] at hv'
    by_cases h0 : r = 0
    · subst h0
      simp only [↓reduceIte, CExpr.evalP, Option.some.injEq] at hv'
      rw [← hv']
      exact hv l hl
    · simp [h0, CExpr.evalP] at hv'

/-- **The body region of a kernel with control flow** (as `ew_body_reach`). -/
theorem cf_body_reach (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {r : CTgtResult} (htgt : cfTgtAnalyze ps body = some r)
    {b : BitVec 64} (hfacts : CFacts b body 0 r.prog) {L : Layout}
    (Pr : Isa.cdna5.State cfg → Prop) {st : Isa.cdna5.State cfg} {s0 : WaveState cfg} {M : Bytes}
    (hJ : MInv inp b body {} L st s0 M) (hpc : s0.pc = b)
    (hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true)
    (hload : AccessOk L ⟨.read, kernAddr s0, r.kargRead⟩)
    (hin : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s0 k, 128⟩)
    (hout : AccessOk L ⟨.write, argPtr ps M s0 r.out, 128⟩) :
    ∃ u w Mt, Reach ((mregion b body.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b body.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b body {} L u w Mt ∧
      (∀ l < 32, ∀ j < 4, Mt ((argPtr ps M s0 r.out).toNat + 4 * l + j) =
        dwordByte (r.val.eval (tgtEnv ps M s0 l)) j) ∧
      (∀ x, x < (argPtr ps M s0 r.out).toNat ∨ (argPtr ps M s0 r.out).toNat + 128 ≤ x →
        Mt x = M x) := by
  obtain ⟨hs, A, hA, hout', hkm, hld⟩ := cfTgtAnalyze_spec htgt
  have hB : CBnd ps L M s0 A :=
    ⟨by rw [hkm]; exact hload, fun p hp => hin p (hld ▸ hp), fun p e he => by
      rw [hout', Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hout⟩
  have hpc0 : s0.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  have hR0 := crel_init ps M hv hex hJ.ready
  obtain ⟨u, w, Mt, hu, hJu, hR⟩ : ∃ u w Mt,
      Reach ((mregion b body.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b body.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b body {} L u w Mt ∧ CRel ps M s0 (tgtEnv ps M s0) A w Mt := by
    unfold runAll at hA
    split at hA
    · rename_i A0 h0
      cases hA
      exact crun_reach hrel hs Pr r.prog.length r.prog 0 _ _ st s0 M (Nat.le_refl _) hfacts h0 hJ
        hpc0 hR0 hB
    · split at hA
      · rename_i A1 h1
        cases hA
        exact runF_reach hrel hs Pr hfacts _ 0 _ [] A h1 hB 0 CState.init st s0 M
          (.inl ⟨rfl, rfl⟩) hJ hpc0 ⟨hR0, fun _ _ => rfl, fun x hx => by cases hx⟩
      · exact runF_reach hrel hs Pr hfacts _ 0 _ [] A hA hB 0 CState.init st s0 M
          (.inl ⟨rfl, rfl⟩) hJ hpc0 ⟨hR0, fun _ _ => rfl, fun x hx => by cases hx⟩
  obtain ⟨E, a, byte, hE, ha, hbyte, hmem⟩ := hR.mem1 r.out r.val hout'
  have hP := hout.1
  have hasc : LaneAsc E a 4 := by
    intro p l hpl hl _ _
    rw [ha p (by omega), ha l hl]
    omega
  refine ⟨u, w, Mt, hu, hJu, fun l hl j hj => ?_, fun x hx => ?_⟩
  · rw [hmem, ← ha l hl, lstoreMem_asc hasc hl (hE l hl) hj, hbyte l hl j hj]
  · rw [hmem]
    refine lstoreMem_out fun l hl _ hc => ?_
    rw [ha l hl] at hc
    omega

/-- **A kernel with control flow, from the entry state to the halt** (as `ew_kernel_ids`). -/
theorem cf_kernel_ids (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {r : CTgtResult} {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b RjLLVM.Fill.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (ewBodyBase b) body st) (hle : Loaded (ewEndBase b body) RjLLVM.Fill.endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (htgt : cfTgtAnalyze ps body = some r) (hfacts : ∀ b, CFacts b body 0 r.prog)
    (hload : AccessOk L ⟨.read, kernAddr s, r.kargRead⟩)
    (hin : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s k, 128⟩)
    (hout : AccessOk L ⟨.write, argPtr ps M s r.out, 128⟩) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((argPtr ps M s r.out).toNat + 4 * l + j) =
          dwordByte (r.val.eval (tgtEnv ps M s l)) j) ∧
      (∀ x, x < (argPtr ps M s r.out).toNat ∨ (argPtr ps M s r.out).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x) := by
  have hw : w0 = {} := waitCounters_eq_of_empty hw0
  subst hw
  have hpc' : (prologueWave s).pc = ewBodyBase b := by rw [prologueWave_pc, hpc]
  have hload' : AccessOk L ⟨.read, kernAddr (prologueWave s), r.kargRead⟩ := by
    rw [kernAddr_prologueWave]; exact hload
  have hv' : ∀ l < 32, (prologueWave s).readCell (.vgpr 0 l) = BitVec.ofNat 32 l := fun l hl => by
    rw [prologueWave_vgpr0]; exact hv l hl
  have hex' : ∀ l < 32, (execOf (prologueWave s)).getLsbD l = true := fun l hl => by
    rw [execOf_prologueWave]; exact hex l hl
  have hin' : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M (prologueWave s) k, 128⟩ :=
    fun k hk => by rw [argPtr_prologueWave]; exact hin k hk
  have hout' : AccessOk L ⟨.write, argPtr ps M (prologueWave s) r.out, 128⟩ := by
    rw [argPtr_prologueWave]; exact hout
  have hcode : ∀ x, L.isCode x = true →
      x < (argPtr ps M s r.out).toNat ∨ (argPtr ps M s r.out).toNat + 128 ≤ x := by
    intro x hx
    by_cases h1 : x < (argPtr ps M s r.out).toNat
    · exact .inl h1
    by_cases h2 : (argPtr ps M s r.out).toNat + 128 ≤ x
    · exact .inr h2
    exfalso
    have hd := (hout.2 (x - (argPtr ps M s r.out).toNat) (show _ < 128 by omega)).2
    rw [show (argPtr ps M s r.out).toNat + (x - (argPtr ps M s r.out).toNat) = x by omega, hx] at hd
    cases hd
  obtain ⟨t, u, v, hJt, hu, hrun, hvm, huniq⟩ :=
    ew_kernel_reach hrel Pr Pb Pe hJ hpc hlb fun t hJt => by
      obtain ⟨u, w, Mt, hu, hJu, -, hframe⟩ := cf_body_reach hrel htgt (hfacts _) Pb hJt hpc' hv'
        hex' hload' hin' hout'
      refine ⟨u, hu, endPre_of_minv hJu rfl (loaded_of_code_bytes hle ?_ ?_)⟩
      · rw [hJu.layout, hJ.layout]
      · intro x hx
        rw [hJ.layout] at hx
        rw [hJu.mem, hframe x (by rw [argPtr_prologueWave]; exact hcode x hx), hJ.mem]
  obtain ⟨u', w, Mt, hu', hJu', hbytes, hframe⟩ := cf_body_reach hrel htgt (hfacts _) Pb hJt hpc'
    hv' hex' hload' hin' hout'
  have he : Outcome.exit u = Outcome.exit u' := Reach.det hu hu' trivial trivial
  injection he with he
  subst he
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · rw [hvm, hJu'.mem, ← argPtr_prologueWave ps M s r.out, hbytes l hl j hj, tgtEnv_prologueWave]
  · rw [hvm, hJu'.mem]
    exact hframe x (by rw [argPtr_prologueWave]; exact hx)

/-- **The statement of `cf_kernel_ids`** for parameters `ps`, body `body` and result `r`. -/
def CFKernel (ps : List Param) (body : Array (BitVec 32)) (r : CTgtResult) : Prop :=
  ∀ {inp : Inputs}, (∀ k, inp.releases k = []) →
  ∀ {b : BitVec 64} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} (_Pr _Pb _Pe : Isa.cdna5.State cfg → Prop),
    MInv inp b RjLLVM.Fill.prologueCode w0 L st s M → s.pc = b →
    Loaded (ewBodyBase b) body st → Loaded (ewEndBase b body) RjLLVM.Fill.endCode st →
    w0.empty = true →
    (∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) →
    (∀ l < 32, (execOf s).getLsbD l = true) →
    AccessOk L ⟨.read, kernAddr s, r.kargRead⟩ →
    (∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s k, 128⟩) →
    AccessOk L ⟨.write, argPtr ps M s r.out, 128⟩ →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((argPtr ps M s r.out).toNat + 4 * l + j) =
          dwordByte (r.val.eval (tgtEnv ps M s l)) j) ∧
      (∀ x, x < (argPtr ps M s r.out).toNat ∨ (argPtr ps M s r.out).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x)

/-- **The kernel theorem of a body with control flow**: `cf_kernel_ids` with the two per-kernel
facts. -/
theorem cf_kernel {ps : List Param} {body : Array (BitVec 32)} {r : CTgtResult}
    (htgt : cfTgtAnalyze ps body = some r) (hfacts : ∀ b, CFacts b body 0 r.prog) :
    CFKernel ps body r := by
  intro _ hrel _ _ _ _ _ _ Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload hin hout
  exact cf_kernel_ids hrel Pr Pb Pe hJ hpc hlb hle hw0 hv hex htgt hfacts hload hin hout

end RjLLVM.Gen.CFG.Target
