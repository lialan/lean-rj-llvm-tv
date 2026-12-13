-- SPDX-License-Identifier: MIT
import RjLLVM.Add3KernelO0.Code
import RjLLVM.ISA.FillEdges

/-!
# `add3_i32` at `-O0`: the prologue, the end of program and the kernel run

The `-O0` copy of `RjLLVM.ISA.Add3Edges`. The prologue and the end of the `-O0` `add3_i32` are
word for word those of `fill_i32` (`Add3KernelO0.prologueCode_eq`, `Add3KernelO0.endCode_eq`), so `RjLLVM.Fill.prologue_reach`,
`RjLLVM.Fill.end_reach` and `RjLLVM.Fill.endPre_of_minv` apply to them unchanged.

`add3_kernel_reach` composes the prologue, a body run given as a hypothesis, and the end into the
run with no exit test (`Reach (mstep ..) noExit st (.halt v)`), and proves that outcome unique.
It is `RjLLVM.Fill.fill_kernel_reach` with the `-O0` body code of `add3_i32`. The body region starts at
the prologue's exit PC (`bodyBase b`) and the end region at the body's (`endBase b`); at the ELF
placement these are `bodyVaddr` and `endVaddr` (`bases_vaddr`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Add3KernelO0

open RjIsa RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Machine
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (prologueWave EndPre prologue_reach end_reach)

-- The launch's register counts: the `-O0` descriptor gives those of `fill_i32` (`fillRegs`:
-- 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-- The body region starts at the prologue's exit PC. -/
abbrev bodyBase (b : BitVec 64) : BitVec 64 := b + BitVec.ofNat 64 (4 * prologueCode.size)

/-- The end region starts at the body's exit PC. -/
abbrev endBase (b : BitVec 64) : BitVec 64 := bodyBase b + BitVec.ofNat 64 (4 * bodyCode.size)

/-- At the ELF placement the region bases are the addresses of `RjLLVM.Add3KernelO0.Code`. -/
theorem bases_vaddr :
    bodyBase (BitVec.ofNat 64 entryVaddr) = BitVec.ofNat 64 bodyVaddr ∧
      endBase (BitVec.ofNat 64 entryVaddr) = BitVec.ofNat 64 endVaddr := by
  decide

/-- **The `-O0` `add3_i32` kernel run, launch state to completion.** From a state `st` at the kernel
entry `b` that meets the prologue's run invariant (and has the body code loaded), if every state
that meets the body's run invariant after the prologue runs the body region to an exit that meets
`EndPre`, then the machine run with no exit test from `st` halts in `v`:

* `t` is the prologue's exit (its wave is `prologueWave s`), `u` the body's exit;
* the halted wave is `endPost` of `u`'s wave, and the bytes of `v` are the bytes of `u`;
* the halt is the only finished outcome of the run from `st`. -/
theorem add3_kernel_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Mem.Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : MemLift.Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MemLift.MInv inp b prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (bodyBase b) bodyCode st)
    (hbody : ∀ t, MemLift.MInv inp (bodyBase b) bodyCode w0 L t (prologueWave s) M →
      ∃ u, Reach ((mregion (bodyBase b) bodyCode.size Pb).sys (mmachine cfg Table.forms5 inp))
          ((mregion (bodyBase b) bodyCode.size Pb).exitTest (mmachine cfg Table.forms5 inp)) t
          (.exit u) ∧ EndPre (endBase b) u) :
    ∃ t u v,
      Reach ((mregion b prologueCode.size Pr).sys (mmachine cfg Table.forms5 inp))
        ((mregion b prologueCode.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit t) ∧
      MemLift.MInv inp (bodyBase b) bodyCode w0 L t (prologueWave s) M ∧
      Reach ((mregion (bodyBase b) bodyCode.size Pb).sys (mmachine cfg Table.forms5 inp))
        ((mregion (bodyBase b) bodyCode.size Pb).exitTest (mmachine cfg Table.forms5 inp)) t
        (.exit u) ∧
      EndPre (endBase b) u ∧
      Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      v.slot.wave = endPost (withClocks inp u.cu.cursor u.slot.wave) .normal ∧
      v.cu.mem.vm.mem = u.cu.mem.vm.mem ∧
      ∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v := by
  rw [prologueCode_eq] at hJ
  obtain ⟨t, ht, -, -, -, -, hJt⟩ := prologue_reach hrel Pr hJ hpc
  have hJ' := hJt _ _ hlb
  obtain ⟨u, hu, hE⟩ := hbody t hJ'
  have hpcu : u.slot.wave.pc = endBase b := mregion_exit_pc hu
  obtain ⟨v, hv, hvw, hvm, -, -⟩ := end_reach hrel Pe hE hpcu
  rw [mregion_sys] at ht hu hv
  have hvn : Reach (mstep cfg Table.forms5 inp) noExit u (.halt v) :=
    reach_noexit_of_not_exit hv (fun _ h => by cases h)
  have hrun : Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) :=
    reach_noexit_seq ht (reach_noexit_seq hu hvn)
  rw [← mregion_sys b prologueCode.size Pr] at ht
  rw [← mregion_sys (bodyBase b) bodyCode.size Pb] at hu
  exact ⟨t, u, v, ht, hJ', hu, hE, hrun, hvw, hvm,
    fun o ho hd => noexit_unique ho hrun hd trivial⟩

end RjLLVM.Add3KernelO0
