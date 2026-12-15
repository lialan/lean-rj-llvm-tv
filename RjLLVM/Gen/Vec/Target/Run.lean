-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Sound
import RjLLVM.Gen.Vec.Target.Alu
import RjLLVM.Gen.Vec.Target.MemStore
import RjLLVM.Refinement.TgtLog

/-!
# The vector class, target side: the machine run of a body

* `VTI.Ok b code k i`: the step fact of instruction `i` at word `k` (the elementwise facts
  `TI.Ok`, the local memory steps `VLoadAt`, `VStoreAt`, the VALU steps `InstOk`, `InstOkM`);
  `VBodyFacts`: the facts of a list that covers the code;
* `VTI.keys`, `vprogKeys`: the access-log keys of a step and of a run;
* `minv_vti_log`: one step keeps the run invariant and appends the step's keys;
* `vtrun_reach_log`: the machine region runs a list to its exit, with the wave and bytes of
  `vtrun`, and appends `vprogKeys`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.AccessLog (LogKey LogExt laneKeys)
open RjLLVM.Gen.Target (TI)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-- **The fact of an instruction**: its step at word `k` of `code` at `b`. -/
def VTI.Ok (b : BitVec 64) (code : Array (BitVec 32)) (k : Nat) : VTI → Prop
  | .ti i => TI.Ok b code k i
  | .gload n D S V sz off => VLoadAt b code k n D S V sz (VTI.io off)
  | .gstore n S V R sz off => VStoreAt b code k n S V R sz (VTI.io off)
  | .pkmax n D a c => InstOk b code k n (wBinary D pkMaxLane a c)
  | .cvtu16 n D a => InstOk b code k n (wUnary D cvtU16Lane a)
  | .cvtbyte N n D a => InstOkM b code k n (wUnary D (f32Byte N) a) bodyMode

/-- The facts of a list of instructions from word `k`, ending at the code's end. -/
inductive VBodyFacts (b : BitVec 64) (code : Array (BitVec 32)) : Nat → List VTI → Prop
  | nil : VBodyFacts b code code.size []
  | cons {k : Nat} {i : VTI} {P : List VTI} :
    VTI.Ok b code k i → VBodyFacts b code (k + i.size) P → VBodyFacts b code k (i :: P)

/-- The log keys of an instruction on the wave `s`, on pages of `pb` bytes. -/
def VTI.keys (pb : Nat) : VTI → WaveState cfg → List LogKey
  | .ti i, s => i.keys pb s
  | .gload _ _ S V sz off, s => laneKeys pb .read (execOf s) (laneAddrs s S V 1 (VTI.io off)) sz
  | .gstore _ S V _ sz off, s =>
    laneKeys pb .write (execOf s) (laneAddrs s S V 1 (VTI.io off)) sz
  | _, _ => []

/-- The log keys of the run of a list. -/
def vprogKeys (pb : Nat) : List VTI → WaveState cfg × Bytes → List LogKey
  | [], _ => []
  | i :: P, (s, M) => i.keys pb s ++ vprogKeys pb P (i.wave s M, i.mem s M)

/-- An issue whose lane function reads MODE keeps the run invariant on a wave with that MODE. -/
theorem minv_aluM_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n : Nat} {W : WaveState cfg → List Operand.Write} {m : BitVec 32}
    (hI : InstOkM b code k n W m) (hm : s.mode = m)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (issuePost s (W s) n) M ∧
      LogExt st.cu.mem.vm u.cu.mem.vm [] := by
  obtain ⟨-, hI⟩ := hI
  obtain ⟨hpl, hst⟩ := hI s hJ.ready hm hpc
  have hst' : (aluMachine cfg).step b code s = .next (postW s (W s) n none) := hst
  obtain ⟨u, h1, h2, h3, h4, h5, h6, h7, hlg⟩ := RjIsa.Logic.Cdna5.MemLift.machine_step_alu hrel hst'
    hJ.wave hJ.ready.iss hJ.idle hJ.loaded
  exact ⟨u, h1, ⟨h2, by rw [h6]; exact hJ.mem, ready_postW n none hJ.ready hpl,
    (wait_postW s (W s) n none).trans hJ.wait, h3, h4, fun j => by rw [h7]; exact hJ.script j,
    by rw [h5]; exact hJ.layout⟩, hlg⟩

/-- **One step keeps the run invariant** and appends the step's keys. -/
theorem minv_vti_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg}
    {s : WaveState cfg} {M : Bytes} {k : Nat} {i : VTI}
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (hI : VTI.Ok b code k i) (hpre : i.Pre w0 L s)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    k < code.size ∧ ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (i.wave s M) (i.mem s M) ∧
      (i.wave s M).pc = b + BitVec.ofNat 64 (4 * (k + i.size)) ∧
      LogExt st.cu.mem.vm u.cu.mem.vm (i.keys L.pageBytes s) := by
  cases i with
  | ti i => exact RjLLVM.Gen.Target.minv_ti_log hrel hroom hI hpre hJ hpc
  | gload n D S V sz off =>
    obtain ⟨u, h1, h2, h3⟩ := minv_vload_log hrel hroom.2.2.1 hI hpre.1 hpre.2 hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc, h3⟩
  | gstore n S V R sz off =>
    obtain ⟨u, h1, h2, h3⟩ := minv_vstore_log hrel hroom.2.2.2 hI hpre.1 hpre.2 hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc, h3⟩
  | pkmax n D a c =>
    obtain ⟨u, h1, h2, h3⟩ := minv_alu_log hrel hI.w rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, post_pc b _ n hpc, h3⟩
  | cvtu16 n D a =>
    obtain ⟨u, h1, h2, h3⟩ := minv_alu_log hrel hI.w rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, post_pc b _ n hpc, h3⟩
  | cvtbyte N n D a =>
    obtain ⟨u, h1, h2, h3⟩ := minv_aluM_log hrel hI hpre hJ hpc
    exact ⟨hI.1, u, h1, h2, post_pc b _ n hpc, h3⟩

/-- **The machine run of a body.** From the run invariant at word `k`, a list whose facts cover
the code from `k` and whose run-time requirements hold, the region runs to its exit with the
wave and bytes of `vtrun`, and appends `vprogKeys` to the log. -/
theorem vtrun_reach_log (hrel : ∀ k, inp.releases k = []) {b : BitVec 64}
    {code : Array (BitVec 32)} {w0 : WaitCounters} {L : Layout} (hs : code.size < 2 ^ 32)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (Pr : Isa.cdna5.State cfg → Prop) :
    ∀ (P : List VTI) (k : Nat) (st : Isa.cdna5.State cfg) (s : WaveState cfg) (M : Bytes),
      VBodyFacts b code k P → MInv inp b code w0 L st s M →
      s.pc = b + BitVec.ofNat 64 (4 * k) → VTPre w0 L P (s, M) →
      ∃ u, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
          ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
        MInv inp b code w0 L u (vtrun P (s, M)).1 (vtrun P (s, M)).2 ∧
        LogExt st.cu.mem.vm u.cu.mem.vm (vprogKeys L.pageBytes P (s, M))
  | [], k, st, s, M, hP, hJ, hpc, _ => by
    cases hP
    exact ⟨st, reach_end hJ hpc hs, hJ, LogExt.refl _⟩
  | i :: P, k, st, s, M, .cons hI hP, hJ, hpc, ⟨hpre, hT⟩ => by
    obtain ⟨hk, u, h1, hJ', hpc', hl⟩ := minv_vti_log hrel hroom hI hpre hJ hpc
    obtain ⟨v, hv1, hv2, hv3⟩ :=
      vtrun_reach_log hrel hs hroom Pr P (k + i.size) u _ _ hP hJ' hpc' hT
    exact ⟨v, reach_step hJ hpc hk hs h1 hv1, hv2, hl.trans hv3⟩

end RjLLVM.Gen.Vec.Target
