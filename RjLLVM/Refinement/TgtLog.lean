-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.TgtTrace
import RjIsa.Logic.Cdna5.Lift.LaneLog

/-!
# The machine's access log of the elementwise kernels (plan §1 item 5, §2 A2)

`RjLLVM.Refinement.TgtAccess` checks the accesses of the decoded instructions (`progAccesses`).
This module checks the accesses the machine itself records. The address space keeps one log
entry (`RjIsa.Mem.Access`) per backing access in `Vm.log`, and its reported faults in
`Vm.faults`. The step and region lemmas of lean-rj-isa state the new entries
(`RjIsa.Verify.AccessLog.LogExt v v' ks`: the log of `v'` is the log of `v` followed by entries
whose keys are `ks`; the faults and the translation-fault count are kept).

## The entries of the body

* `TI.keys pb i s`: the log keys of instruction `i` on the wave `s`, on pages of `pb` bytes. An
  `s_load` logs one complete read per page chunk of its `4·cnt` kernarg bytes. A per-lane
  `global_load_b32` / `global_store_b32` logs one complete access per page chunk of each
  lane-ordered run of its EXEC lanes (adjacent lanes at consecutive slots form one run). The
  other instructions log nothing.
* `progKeys pb P (s, M)`: the keys of the run of `P`, instruction after instruction.
* `trun_reach_log`: the body region's run appends exactly `progKeys` to the log.

## From the launch to the halt

`ew_kernel_ids_log` composes the prologue (`lift_run_mem_log`: no entry), the body
(`trun_reach_log`) and `s_endpgm` (`machine_step_end_log`: no entry). `ew_tgt_log`: the launched
machine halts, and the log at the halt is the launched log followed by entries whose keys are
`progKeys` of the body from its entry (`bodyEntry`).

## Permitted entries

`keys_cover`: every byte of every entry of `progKeys P x` is a byte of an access in
`progAccesses P x` of the same kind. `EntryPermitted` reads `Permitted` for one log entry: it is
complete, and each of its bytes may be used by its operation (a write only to the output
buffer, a read only from the kernarg segment or a read buffer). `ew_log_permitted`: for every
input of the contract and every machine environment, every run from the launch to a halt appends
only `EntryPermitted` entries and reports no new fault. `EWTV3.log_permitted` adds this to the
halt of an `EWTV3` instance. `EWLogPermitted F` is its statement; it is the field `accessLog` of
the certificate evidence `RjLLVM.Strict.SyncEvidence` (`EWLogPermitted.of_ewtv3`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.AccessLog (LogKey LogExt transferKeys laneKeys)
open RjLLVM.Fill (prologueWave EndPre endPre_of_minv waitCounters_eq_of_empty prologueWave_pc
  prologueWave_vgpr0 execOf_prologueWave kernAddr_prologueWave prologue_reach kernAddr)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## The log keys of the body -/

/-- **The log keys of an instruction** on the wave `s`, on pages of `pb` bytes. -/
def TI.keys (pb : Nat) : TI → WaveState cfg → List LogKey
  | .sload _ _ _ cnt S off, s =>
    transferKeys pb .read (sA S (off : Int) (Operand.readLoc s)).toNat (4 * cnt)
  | .lload _ _ S V, s => laneKeys pb .read (execOf s) (laneAddrs s S V 4 0) 4
  | .lstore _ S V _, s => laneKeys pb .write (execOf s) (laneAddrs s S V 4 0) (4 * 1)
  | .bload _ _ V R c, s => laneKeys pb .read (Buf.bmask s R V c) (Buf.baddr s R V c) 4
  | .bstore _ V R _ c, s => laneKeys pb .write (Buf.bmask s R V c) (Buf.baddr s R V c) 4
  | _, _ => []

/-- **The log keys of the run of a list** from the wave and bytes `x`, in order. -/
def progKeys (pb : Nat) : List TI → WaveState cfg × Bytes → List LogKey
  | [], _ => []
  | i :: P, (s, M) => i.keys pb s ++ progKeys pb P (i.wave s M, i.mem s M)

/-- `minv_ti` with the log: the step appends the instruction's keys. -/
theorem minv_ti_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k : Nat} {i : TI}
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (hI : TI.Ok b code k i) (hpre : i.Pre w0 L s)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    k < code.size ∧ ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (i.wave s M) (i.mem s M) ∧
      (i.wave s M).pc = b + BitVec.ofNat 64 (4 * (k + i.size)) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm (i.keys L.pageBytes s) := by
  cases i with
  | sload cls n D cnt S off =>
    obtain ⟨u, h1, h2, h3⟩ := minv_sload_log hrel ⟨hroom.1, hroom.2.1⟩ hI hpre hJ hpc
    exact ⟨hI.lt, u, h1, h2, post_pc b _ n hpc, h3⟩
  | wait cls n imm =>
    obtain ⟨u, h1, h2, h3⟩ :=
      minv_alu_log hrel hI (by simp only [Option.all_some]; exact hpre) hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc, h3⟩
  | nop cls n =>
    obtain ⟨u, h1, h2, h3⟩ := minv_alu_log hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc, h3⟩
  | smov D S =>
    obtain ⟨u, h1, h2, h3⟩ := minv_alu_log hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ 1 _ hpc, h3⟩
  | vmov n D a =>
    obtain ⟨u, h1, h2, h3⟩ := minv_alu_log hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc, h3⟩
  | vbin op n D a c =>
    obtain ⟨u, h1, h2, h3⟩ := minv_alu_log hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc, h3⟩
  | vtern op n D a c e =>
    obtain ⟨u, h1, h2, h3⟩ := minv_alu_log hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc, h3⟩
  | lload n D S V =>
    obtain ⟨u, h1, h2, h3⟩ := minv_lload_log hrel hroom.2.2.1 hI hpre.1 hpre.2 hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc, h3⟩
  | lstore n S V R =>
    obtain ⟨u, h1, h2, h3⟩ := minv_lstore_log hrel hroom.2.2.2 hI hpre.1 hpre.2 hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc, h3⟩
  | bload n D V R c =>
    obtain ⟨hb, ha⟩ := hpre
    obtain ⟨u, h1, h2, h3⟩ := Buf.minv_bload_log hrel hroom.2.2.1 hI hb.exec hb.ty hb.sw hb.oob
      hb.asc ha hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc, h3⟩
  | bstore n V R S c =>
    obtain ⟨hb, ha⟩ := hpre
    obtain ⟨u, h1, h2, h3⟩ := Buf.minv_bstore_log hrel hroom.2.2.2 hI hb.exec hb.ty hb.sw hb.oob
      hb.asc ha hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc, h3⟩

/-- **The body run's log.** `trun_reach` with the log: the region's run appends the keys
`progKeys` of the list to the log, and keeps the faults. -/
theorem trun_reach_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} (hs : code.size < 2 ^ 32)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (Pr : Isa.cdna5.State cfg → Prop) :
    ∀ (P : List TI) (k : Nat) (st : Isa.cdna5.State cfg) (s : WaveState cfg) (M : Bytes),
      BodyFacts b code k P → MInv inp b code w0 L st s M →
      s.pc = b + BitVec.ofNat 64 (4 * k) → TPre w0 L P (s, M) →
      ∃ u, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
          ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
        MInv inp b code w0 L u (trun P (s, M)).1 (trun P (s, M)).2 ∧
        LogExt st.cu.mem.vm u.cu.mem.vm (progKeys L.pageBytes P (s, M))
  | [], k, st, s, M, hP, hJ, hpc, _ => by
    cases hP
    exact ⟨st, reach_end hJ hpc hs, hJ, LogExt.refl _⟩
  | i :: P, k, st, s, M, .cons hI hP, hJ, hpc, ⟨hpre, hT⟩ => by
    obtain ⟨hk, u, h1, hJ', hpc', hl⟩ := minv_ti_log hrel hroom hI hpre hJ hpc
    obtain ⟨v, hv1, hv2, hv3⟩ :=
      trun_reach_log hrel hs hroom Pr P (k + i.size) u _ _ hP hJ' hpc' hT
    exact ⟨v, reach_step hJ hpc hk hs h1 hv1, hv2, hl.trans hv3⟩

/-- **The prologue appends no log entry** (`lift_run_mem_log`). -/
theorem prologue_reach_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr : Isa.cdna5.State cfg → Prop) (hJ : MInv inp b RjLLVM.Fill.prologueCode w0 L st s M)
    (hpc : s.pc = b) :
    ∃ u, Reach ((mregion b RjLLVM.Fill.prologueCode.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b RjLLVM.Fill.prologueCode.size Pr).exitTest (mmachine cfg Table.forms5 inp))
        st (.exit u) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  have hpc0 : s.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; simp
  obtain ⟨n, hn⟩ := RjLLVM.Fill.prologue_issue_reach hJ.ready hpc0
  obtain ⟨u, hu, -, -, -, -, -, hl⟩ := lift_run_mem_log (P := Pr) hrel n hn hJ.wave
    hJ.ready.iss hJ.idle hJ.loaded
  exact ⟨u, hu, hl⟩

/-- **`s_endpgm` appends no log entry** (`machine_step_end_log`). -/
theorem end_reach_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {st : Isa.cdna5.State cfg} (Pe : Isa.cdna5.State cfg → Prop) (h : EndPre b st)
    (hpc : st.slot.wave.pc = b) :
    ∃ u, Reach ((mregion b RjLLVM.Fill.endCode.size Pe).sys (mmachine cfg Table.forms5 inp))
        ((mregion b RjLLVM.Fill.endCode.size Pe).exitTest (mmachine cfg Table.forms5 inp))
        st (.halt u) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  obtain ⟨u, hst, -, -, -, -, hl⟩ := machine_step_end_log (table := Table.forms5) (inp := inp) b
    (j := 0) rfl (hrel _) h.idle h.loaded h.iss (by decide) (by rw [hpc]; simp)
    RjLLVM.Fill.dec_end (by decide) (by decide) RjLLVM.Fill.forms5_end rfl rfl rfl rfl
    RjLLVM.Fill.endForm_kernel (by kernel_rfl) RjLLVM.Fill.end_body rfl rfl rfl h.empty
  refine ⟨u, ⟨1, ?_⟩, hl⟩
  have hex : (mregion b RjLLVM.Fill.endCode.size Pe).exitTest
      (mmachine cfg Table.forms5 inp) st = false := by
    rw [mregion_exitTest, hpc]
    simp only [show RjLLVM.Fill.endCode.size = 1 from rfl, RjLLVM.Fill.ne_add_four,
      decide_false]
  simp only [Logic.run, hex, Bool.false_eq_true, ↓reduceIte]
  rw [show (mregion b RjLLVM.Fill.endCode.size Pe).sys (mmachine cfg Table.forms5 inp) st =
    (mmachine cfg Table.forms5 inp).step b () st from rfl, hst]
  rfl

/-- `ew_body_reach` with the log: the body region appends `progKeys` of the body. -/
theorem ew_body_reach_log (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {r : TgtResult} (htgt : tgtAnalyze ps body = some r)
    {b : BitVec 64} (hfacts : BodyFacts b body 0 r.prog) {L : Layout}
    (Pr : Isa.cdna5.State cfg → Prop) {st : Isa.cdna5.State cfg} {s0 : WaveState cfg} {M : Bytes}
    (hJ : MInv inp b body {} L st s0 M) (hpc : s0.pc = b)
    (hv : ∀ l < 32, s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true)
    (hload : AccessOk L ⟨.read, kernAddr s0, r.kargRead⟩)
    (hin : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s0 k, 128⟩)
    (hout : AccessOk L ⟨.write, argPtr ps M s0 r.out, 128⟩)
    (hx32 : execOf s0 = 0xFFFFFFFF#64) (hvs : VSharpOk ps M s0) :
    ∃ u w Mt, Reach ((mregion b body.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b body.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
      MInv inp b body {} L u w Mt ∧
      (∀ x, x < (argPtr ps M s0 r.out).toNat ∨ (argPtr ps M s0 r.out).toNat + 128 ≤ x →
        Mt x = M x) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm (progKeys L.pageBytes r.prog (s0, M)) := by
  obtain ⟨hs, A, hA, hout', hkm, hld⟩ := tgtAnalyze_spec htgt
  have hB : Bnd ps L M s0 A :=
    ⟨by rw [hkm]; exact hload, fun p hp => hin p (hld ▸ hp), fun p e he => by
      rw [hout', Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact hout, hx32, hvs⟩
  obtain ⟨hT, hR⟩ := run_sound (L := L) hex r.prog hA (rel_init ps M hv) hB
  have hroom : (({} : WaitCounters).kmcnt.toNat < 30 ∧ ({} : WaitCounters).lgkmcnt.toNat < 62 ∧
      ({} : WaitCounters).vmcnt.toNat < 63 ∧ ({} : WaitCounters).vscnt.toNat < 63) := by decide
  have hpc0 : s0.pc = b + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; exact (BitVec.add_zero b).symm
  obtain ⟨u, hu, hJu, hl⟩ := trun_reach_log hrel hs hroom Pr r.prog 0 st s0 M hfacts hJ hpc0 hT
  obtain ⟨a, byte, ha, -, hmem⟩ := hR.mem1 r.out r.expr hout'
  refine ⟨u, _, _, hu, hJu, fun x hx => ?_, hl⟩
  rw [hmem]
  refine lstoreMem_out fun l hl _ hc => ?_
  rw [ha l hl] at hc
  omega

/-- **The kernel run's log, launch state to the halt** (`ew_kernel_ids` with the log): the run
halts in `v`, and the log of `v` is the entry log followed by entries whose keys are
`progKeys` of the body from the prologue's exit wave. -/
theorem ew_kernel_ids_log (hrel : ∀ k, inp.releases k = []) {ps : List Param}
    {body : Array (BitVec 32)} {r : TgtResult} {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b RjLLVM.Fill.prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (ewBodyBase b) body st) (hle : Loaded (ewEndBase b body) RjLLVM.Fill.endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (htgt : tgtAnalyze ps body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hload : AccessOk L ⟨.read, kernAddr s, r.kargRead⟩)
    (hin : ∀ k ∈ r.loads, AccessOk L ⟨.read, argPtr ps M s k, 128⟩)
    (hout : AccessOk L ⟨.write, argPtr ps M s r.out, 128⟩)
    (hx32 : execOf s = 0xFFFFFFFF#64) (hvs : VSharpOk ps M s) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      LogExt st.cu.mem.vm v.cu.mem.vm (progKeys L.pageBytes r.prog (prologueWave s, M)) := by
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
  have hx32' : execOf (prologueWave s) = 0xFFFFFFFF#64 := by rw [execOf_prologueWave]; exact hx32
  have hvs' : VSharpOk ps M (prologueWave s) := by
    simp only [VSharpOk, kernAddr_prologueWave]; exact hvs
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
  obtain ⟨u, w, Mt, hu, hJu, hframe, hlu⟩ :=
    ew_body_reach_log hrel htgt (hfacts _) Pb hJ' hpc' hv' hex' hload' hin' hout' hx32' hvs'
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
  refine ⟨v, reach_noexit_seq ht (reach_noexit_seq hu hvn), ?_⟩
  exact (hlt.trans (hlu.trans hlv)).keys (by simp)

end RjLLVM.Gen.Target

namespace RjLLVM.Refinement.TV3

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.MemLift (AccessOk DataAccess Bytes MInv)
open RjIsa.Logic.Cdna5.Lift (mstep laneAddr laneAddrs noExit reach_noexit_seq noexit_unique)
open RjIsa.Verify.AccessLog (LogKey LogExt key mem_transferKeys)
open RjLLVM.Gen RjLLVM.Gen.Target

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## Every logged byte is a byte of a decoded access -/

/-- **Every byte of every log entry of a run** is a byte of an access of the run
(`progAccesses`) of the same kind; every entry is complete. -/
theorem keys_cover (pb : Nat) : ∀ (P : List TI) (x : WaveState cfg × Bytes) (k : LogKey),
    k ∈ progKeys pb P x → k.outcome = .complete ∧ ∀ j < k.size, ∃ a ∈ progAccesses P x,
      a.addr.toNat ≤ k.addr + j ∧ k.addr + j < a.addr.toNat + a.size ∧
      ((k.op = .write ∧ a.kind = .write) ∨ (k.op = .read ∧ k.kind = some .read ∧ a.kind = .read))
  | [], _, k, h => by simp [progKeys] at h
  | i :: P, (s, M), k, h => by
    simp only [progKeys, List.mem_append] at h
    simp only [progAccesses]
    rcases h with h | h
    · have hlane : ∀ {l}, l ∈ Lanes.lanesOf (execOf s).toNat 32 → l ∈ execLanes s := by
        intro l hl
        obtain ⟨h1, h2⟩ := RjIsa.Verify.MachineMem.mem_lanesOf.1 hl
        rw [BitVec.testBit_toNat] at h2
        simp only [execLanes, List.mem_filter, List.mem_range]
        exact ⟨h1, h2⟩
      cases i with
      | sload cls n D cnt S off =>
        obtain ⟨m1, m2, m3, -, m5⟩ := mem_transferKeys h
        refine ⟨m3, fun j hj => ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
          by dsimp only; omega, by dsimp only; omega, ?_⟩⟩
        rcases m5 with ⟨-, -, h⟩ | ⟨h1, h2, -⟩
        · cases h
        · exact .inr ⟨h1, h2, rfl⟩
      | lload n D S V =>
        obtain ⟨m1, -, m3, m4⟩ := RjIsa.Logic.Cdna5.Lift.mem_laneKeys (by decide) h
        refine ⟨m1, fun j hj => ?_⟩
        obtain ⟨l, hl, h1, h2⟩ := m4 j hj
        refine ⟨⟨.read, laneAddr s S V 4 0 l, 4⟩,
          List.mem_append_left _ (List.mem_map.2 ⟨l, hlane hl, rfl⟩), h1, h2, ?_⟩
        rcases m3 with ⟨-, -, h⟩ | ⟨h1, h2, -⟩
        · cases h
        · exact .inr ⟨h1, h2, rfl⟩
      | lstore n S V R =>
        obtain ⟨m1, -, m3, m4⟩ := RjIsa.Logic.Cdna5.Lift.mem_laneKeys (by decide) h
        refine ⟨m1, fun j hj => ?_⟩
        obtain ⟨l, hl, h1, h2⟩ := m4 j hj
        refine ⟨⟨.write, laneAddr s S V 4 0 l, 4 * 1⟩,
          List.mem_append_left _ (List.mem_map.2 ⟨l, hlane hl, rfl⟩), h1, h2, ?_⟩
        rcases m3 with ⟨h1, -, -⟩ | ⟨-, -, h⟩
        · exact .inl ⟨h1, rfl⟩
        · exact absurd rfl h
      | bload n D V R c =>
        obtain ⟨m1, -, m3, m4⟩ := RjIsa.Logic.Cdna5.Lift.mem_laneKeys (by decide) h
        refine ⟨m1, fun j hj => ?_⟩
        obtain ⟨l, hl, h1, h2⟩ := m4 j hj
        obtain ⟨hl32, hv⟩ := Buf.mem_lanesOf_bmask.1 hl
        have ha : (BitVec.ofNat 64 (Buf.baddr s R V c l)).toNat = Buf.baddr s R V c l := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Buf.baddr_lt s R V c l)]
        refine ⟨⟨.read, BitVec.ofNat 64 (Buf.baddr s R V c l), 4⟩,
          List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_filter.2
            ⟨List.mem_range.2 hl32, hv⟩, rfl⟩), by dsimp only; omega, by dsimp only; omega, ?_⟩
        rcases m3 with ⟨-, -, h⟩ | ⟨h1, h2, -⟩
        · cases h
        · exact .inr ⟨h1, h2, rfl⟩
      | bstore n V R S c =>
        obtain ⟨m1, -, m3, m4⟩ := RjIsa.Logic.Cdna5.Lift.mem_laneKeys (by decide) h
        refine ⟨m1, fun j hj => ?_⟩
        obtain ⟨l, hl, h1, h2⟩ := m4 j hj
        obtain ⟨hl32, hv⟩ := Buf.mem_lanesOf_bmask.1 hl
        have ha : (BitVec.ofNat 64 (Buf.baddr s R V c l)).toNat = Buf.baddr s R V c l := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Buf.baddr_lt s R V c l)]
        refine ⟨⟨.write, BitVec.ofNat 64 (Buf.baddr s R V c l), 4⟩,
          List.mem_append_left _ (List.mem_map.2 ⟨l, List.mem_filter.2
            ⟨List.mem_range.2 hl32, hv⟩, rfl⟩), by dsimp only; omega, by dsimp only; omega, ?_⟩
        rcases m3 with ⟨h1, -, -⟩ | ⟨-, -, h⟩
        · exact .inl ⟨h1, rfl⟩
        · exact absurd rfl h
      | wait | nop | smov | vmov | vbin | vtern => simp [TI.keys] at h
    · obtain ⟨m1, m2⟩ := keys_cover pb P _ k h
      refine ⟨m1, fun j hj => ?_⟩
      obtain ⟨a, ha, r⟩ := m2 j hj
      exact ⟨a, List.mem_append_right _ ha, r⟩

/-! ## Permitted log entries -/

section Perm

variable (ps : List Param) (bases : Nat → Nat) (out : Nat)

/-- **A log entry the contract permits**: it is complete, and each of its bytes may be used by
its operation: a write only to the output buffer, a read (of kind `read`) only from the kernarg
segment or a read buffer. -/
def EntryPermitted (k : LogKey) (readable : Nat → Bool := fun _ => true) : Prop :=
  k.outcome = .complete ∧ ∀ j < k.size,
    (k.op = .write ∧ WriteOk bases out (k.addr + j)) ∨
      (k.op = .read ∧ k.kind = some .read ∧ ReadOk ps bases out (k.addr + j) readable)

end Perm

/-- The entries of a run whose accesses are all `Permitted` are `EntryPermitted`. -/
theorem entryPermitted_of_mem {ps : List Param} {bases : Nat → Nat} {out pb : Nat} {readable : Nat → Bool}
    {P : List TI} {x : WaveState cfg × Bytes}
    (hP : ∀ a ∈ progAccesses P x, Permitted ps bases out a readable) {k : LogKey}
    (hk : k ∈ progKeys pb P x) : EntryPermitted ps bases out k readable := by
  obtain ⟨m1, m2⟩ := keys_cover pb P x k hk
  refine ⟨m1, fun j hj => ?_⟩
  obtain ⟨a, ha, h1, h2, h3⟩ := m2 j hj
  have hb := (hP a ha).2 (k.addr + j - a.addr.toNat) (by omega)
  rw [show a.addr.toNat + (k.addr + j - a.addr.toNat) = k.addr + j by omega] at hb
  rcases h3 with ⟨ho, hk⟩ | ⟨ho, hkk, hk⟩
  · rw [hk] at hb; exact .inl ⟨ho, hb⟩
  · rw [hk] at hb; exact .inr ⟨ho, hkk, hb⟩

/-! ## The elementwise kernels -/

section Entry

variable {sp : EWSpec} {body : Array (BitVec 32)}

set_option maxHeartbeats 1000000 in
/-- **The log from the entry.** From a machine state `st` that meets the entry assumption, the
machine halts in `v`, and the log of `v` is the log of `st` followed by entries whose keys are
`progKeys` of the body from its entry (`bodyEntryE`), on the pages of `st`'s layout; the faults
are those of `st`. -/
theorem ew_tgt_log_entry {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) {bufs : Nat → Fin 32 → BitVec 32}
    {args : Nat → BitVec 32} {b : Nat} {st : Isa.cdna5.State cfg}
    (hE : AbiEntry (ewText body) sp.params bases bufs args b st) {inp : Inputs}
    (hrel : NoExternalReleases inp) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      LogExt st.cu.mem.vm v.cu.mem.vm
        (progKeys st.cu.mem.vm.layout.pageBytes r.prog (bodyEntryE st inp)) := by
  have hacc : ∀ {k}, isPtrAt sp.params k = true → ∀ kind, (kind = .read ∨ kind = .write) →
      AccessOk st.cu.mem.vm.layout ⟨kind, argPtr sp.params st.cu.mem.vm.mem.get (s0E st inp) k,
        128⟩ := fun hk kind hkind => by
    rw [s0E_argPtr hc hE inp hk]
    exact abiEntry_bufAcc hc hE hk kind hkind
  exact ew_kernel_ids_log hrel (fun _ => True) (fun _ => True) (fun _ => True)
    (abiEntry_minv hE inp) hE.pc (abiEntry_body hE) (abiEntry_end hE)
    (by decide) (fun l hl => by rw [s0E_readCell]; exact hE.v0 l hl)
    (fun l hl => by rw [s0E_exec hE]; revert l; decide) htgt hfacts
    (abiEntry_kargAcc hE inp hkr)
    (fun k hk => hacc (hloads k hk).1 .read (.inl rfl))
    (by rw [hout]; exact hacc hptr .write (.inr rfl)) (s0E_exec hE inp) (s0E_vsharp hc hE inp)

/-- **Every entry the machine logs is permitted** (plan §1 item 5, §2 A2), from the entry. For
a body that the target analysis accepts (`r`), with the output of the source (`hout`) and loads
only from pointer parameters other than the output (`hloads`): for a machine state `st` that
meets the entry assumption on an input of the contract and every machine environment of the
model, every run from `st` to a halt `v` appends to the log only entries that are
`EntryPermitted`, and reports no new fault. -/
theorem ew_log_permitted_entry {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) {bufs : Nat → Fin 32 → BitVec 32}
    {args : Nat → BitVec 32} {b : Nat} {st : Isa.cdna5.State cfg}
    (hE : AbiEntry (ewText body) sp.params bases bufs args b st) {inp : Inputs}
    (hrel : NoExternalReleases inp)
    (readable : Nat → Bool := fun _ => true)
    (hallow : ∀ k ∈ r.loads, readable k = true := by intros; rfl) :
    ∀ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) →
      ∃ es : List Access,
        v.cu.mem.vm.log = st.cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = st.cu.mem.vm.faults ∧
        ∀ e ∈ es, EntryPermitted sp.params bases sp.out (key e) readable := by
  intro v hv
  obtain ⟨v', hv', ⟨⟨es, hlog, hkeys⟩, hf, -⟩⟩ :=
    ew_tgt_log_entry htgt hfacts hkr hloads hout hptr hc hE hrel
  have e : Outcome.halt v = Outcome.halt v' := noexit_unique hv hv' trivial trivial
  injection e with e
  subst e
  refine ⟨es, hlog, hf, fun e he => ?_⟩
  have hk : key e ∈ progKeys st.cu.mem.vm.layout.pageBytes r.prog (bodyEntryE st inp) := by
    rw [← hkeys]; exact List.mem_map_of_mem he
  exact entryPermitted_of_mem (ew_tgt_access_entry htgt hkr hloads hout hptr hc hE inp readable hallow) hk

/-- **The halt of a `TV3At` instance logs only permitted entries.** For a family of entry
states that meet the entry assumption on the contract: for every input of the contract and
every machine environment of the model, the machine halts from `init i` in a unique `v`, and `v`
appends to the log of `init i` only `EntryPermitted` entries and no fault. -/
theorem TV3At.log_permitted {D : LeanNanoLlvm.AST.Definition}
    {dl : LeanNanoLlvm.AST.DataLayout} {init : EWIn → Isa.cdna5.State cfg}
    (h : TV3At D dl sp init) {eb : EWIn → Nat}
    (hE : ∀ i, ewC sp i → AbiEntry (ewText body) sp.params i.bases i.bufs i.args (eb i) (init i))
    (hptr : isPtrAt sp.params sp.out = true) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out) :
    ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (init i) (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (init i) o → o.Done → o = .halt v) ∧
        ∃ es : List Access,
          v.cu.mem.vm.log = (init i).cu.mem.vm.log ++ es.toArray ∧
          v.cu.mem.vm.faults = (init i).cu.mem.vm.faults ∧
          ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e) := by
  intro i hi inp hrel
  obtain ⟨v, hv, hu, -⟩ := (h.2 i hi).2.2 inp hrel
  exact ⟨v, hv, hu,
    ew_log_permitted_entry htgt hfacts hkr hloads hout hptr hi (hE i hi) hrel
      (fun _ => true) (by intros; rfl) v hv⟩

end Entry

section EW

variable {B : ByteArray} {name : String} {sp : EWSpec} {body : Array (BitVec 32)}

/-- **The log of the launched machine** (`ew_tgt_log_entry` at the launched state). -/
theorem ew_tgt_log (F : ObjFacts B name sp.params body) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) {bases : Nat → Nat}
    (hc : EWLaunchContract sp.params bases) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) {inp : Inputs} (hrel : NoExternalReleases inp) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F bases bufs args) (.halt v) ∧
      LogExt (stR F bases bufs args).cu.mem.vm v.cu.mem.vm
        (progKeys (stR F bases bufs args).cu.mem.vm.layout.pageBytes r.prog
          (bodyEntry F bases bufs args inp)) :=
  ew_tgt_log_entry htgt hfacts hkr hloads hout hptr hc (ew_launch_abiEntry F bufs args hc) hrel

/-- **Every entry the launched machine logs is permitted** (`ew_log_permitted_entry` at the
launched state). -/
theorem ew_log_permitted (F : ObjFacts B name sp.params body) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out)
    (hptr : isPtrAt sp.params sp.out = true) :
    ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
      ∀ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) (.halt v) →
        ∃ es : List Access,
          v.cu.mem.vm.log = (stR F i.bases i.bufs i.args).cu.mem.vm.log ++ es.toArray ∧
          v.cu.mem.vm.faults = (stR F i.bases i.bufs i.args).cu.mem.vm.faults ∧
          ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e) :=
  fun i hi _ hrel => ew_log_permitted_entry htgt hfacts hkr hloads hout hptr hi (stF_abiEntry F hi)
    hrel

/-- **The halt of an `EWTV3` instance logs only permitted entries** (`TV3At.log_permitted` at
the launched states). -/
theorem EWTV3.log_permitted {D : LeanNanoLlvm.AST.Definition}
    {dl : LeanNanoLlvm.AST.DataLayout} {F : ObjFacts B name sp.params body}
    (h : EWTV3 D dl B name sp F) (hptr : isPtrAt sp.params sp.out = true) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out) :
    ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) o →
          o.Done → o = .halt v) ∧
        ∃ es : List Access,
          v.cu.mem.vm.log = (stR F i.bases i.bufs i.args).cu.mem.vm.log ++ es.toArray ∧
          v.cu.mem.vm.faults = (stR F i.bases i.bufs i.args).cu.mem.vm.faults ∧
          ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e) :=
  h.toAt.log_permitted (fun _ hi => stF_abiEntry F hi) hptr htgt hfacts hkr hloads hout

/-- **The access log of the launched machine is permitted** (the statement of
`EWTV3.log_permitted`, as a field of `RjLLVM.Strict.SyncEvidence`): for every input of the
contract and every environment of the model, the launched machine halts in a unique `v`, and
`v` appends to the launched log only `EntryPermitted` entries and reports no new fault. -/
def EWLogPermitted (F : ObjFacts B name sp.params body) : Prop :=
  ∀ i, ewC sp i → ∀ inp : Inputs, NoExternalReleases inp →
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (stR F i.bases i.bufs i.args) o →
        o.Done → o = .halt v) ∧
      ∃ es : List Access,
        v.cu.mem.vm.log = (stR F i.bases i.bufs i.args).cu.mem.vm.log ++ es.toArray ∧
        v.cu.mem.vm.faults = (stR F i.bases i.bufs i.args).cu.mem.vm.faults ∧
        ∀ e ∈ es, EntryPermitted sp.params i.bases sp.out (key e)

/-- `EWLogPermitted` of an `EWTV3` instance (`EWTV3.log_permitted`). -/
theorem EWLogPermitted.of_ewtv3 {D : LeanNanoLlvm.AST.Definition}
    {dl : LeanNanoLlvm.AST.DataLayout} {F : ObjFacts B name sp.params body}
    (h : EWTV3 D dl B name sp F) (hptr : isPtrAt sp.params sp.out = true) {r : TgtResult}
    (htgt : tgtAnalyze sp.params body = some r) (hfacts : ∀ b, BodyFacts b body 0 r.prog)
    (hkr : r.kargRead ≤ 4096)
    (hloads : ∀ k ∈ r.loads, isPtrAt sp.params k = true ∧ k ≠ sp.out) (hout : r.out = sp.out) :
    EWLogPermitted F :=
  EWTV3.log_permitted h hptr htgt hfacts hkr hloads hout

end EW

end RjLLVM.Refinement.TV3
