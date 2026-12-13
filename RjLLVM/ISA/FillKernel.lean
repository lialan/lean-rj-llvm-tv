-- SPDX-License-Identifier: MIT
import RjLLVM.ISA.FillEdges
import RjLLVM.ISA.FillBody
import RjLLVM.ISA.FillRegs

/-!
# `fill_i32`: the kernel run from the entry state to the halt

`fill_kernel_ids` closes `fill_kernel_reach` with the body run `body_reach_ids`. The result is
stated on the entry state: the wave `s` (with the inputs' clocks) and the bytes `M`.

* The prologue keeps `s[0:1]`, `v0` and EXEC (`prologueWave_sgpr`, `prologueWave_vgpr0`,
  `execOf_prologueWave`), so the kernarg address (`kernAddr`), the output pointer (`outPtr`) and
  the value (`fillValue`) the body reads are those of the entry wave (`kernAddr_prologueWave`,
  `outPtr_prologueWave`, `fillValue_prologueWave`).
* The end code stays loaded across the body (`loaded_of_code_bytes`): the body writes only the
  128 output bytes, which are data bytes (`DataOk`: not on a code page), and the code bytes are
  on code pages (`Loaded.lines`). So no separate non-overlap premise is needed.
* `w0.empty` gives the counter room and the satisfied `s_wait_kmcnt 0` of `body_reach_ids`, and
  the empty counters `s_endpgm` needs at the body exit (the body's counters are `w0` again).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Fill

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes smemAddr)
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift

-- The launch's register counts (`fillRegs`: 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs


variable {inp : Inputs}

/-! ## What the prologue keeps -/

theorem prologueWave_sgpr (s : WaveState cfg) {i : Nat} (hi : i < 64) :
    (prologueWave s).readCell (.sgpr i) = s.readCell (.sgpr i) := by
  rw [prologueWave_eq]
  simp only [WaveState.readCell, vget]
  split
  · simp [show (64 : Nat) ≠ i by omega, show (65 : Nat) ≠ i by omega]
  · rfl

theorem prologueWave_vgpr0 (s : WaveState cfg) (l : Nat) :
    (prologueWave s).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) := by
  rw [prologueWave_eq]; rfl

theorem execOf_prologueWave (s : WaveState cfg) : execOf (prologueWave s) = execOf s := by
  rw [Examples.Cdna5.execOf_eq, Examples.Cdna5.execOf_eq, prologueWave_eq]; rfl

theorem kernAddr_prologueWave (s : WaveState cfg) : kernAddr (prologueWave s) = kernAddr s := by
  rw [kernAddr_eq, kernAddr_eq, prologueWave_sgpr s (i := 0) (by decide),
    prologueWave_sgpr s (i := 1) (by decide)]

theorem outPtr_prologueWave (M : Bytes) (s : WaveState cfg) :
    outPtr M (prologueWave s) = outPtr M s := by
  simp only [outPtr, kernAddr_prologueWave]

theorem fillValue_prologueWave (M : Bytes) (s : WaveState cfg) :
    fillValue M (prologueWave s) = fillValue M s := by
  simp only [fillValue, kernAddr_prologueWave]

/-! ## Empty counters -/

theorem waitCounters_eq_of_empty {w : WaitCounters} (h : w.empty = true) : w = {} := by
  cases w
  simp only [WaitCounters.empty, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rfl

/-! ## The kernel -/

/-- **The `fill_i32` kernel, from the entry state to the halt.** From a state `st` at the kernel
entry `b` that meets the run invariant of the prologue (wave `s` with the inputs' clocks,
bytes `M`, counters `w0` all zero, layout `L`), with the body and end code loaded at their
bases, `v0[l] = l` and EXEC holding lanes 0-31, the 12 kernarg bytes readable, and the 128 bytes
at the output pointer below `2^64` and writable data, the machine run with no exit test halts
in `v`, its only finished outcome, and

* byte `j < 4` of each slot `l < 32` at `outPtr M s + 4 l` is byte `j` of the kernarg dword at
  offset 8 (`fillValue M s`), the backing byte `kernAddr s + 8 + j`;
* every byte outside `[outPtr M s, outPtr M s + 128)` is the entry byte.

`kernAddr s` is `s[0:1]` of the entry wave with the low two bits cleared (`kernAddr_eq`),
`outPtr M s` the 64-bit pointer at that address. -/
theorem fill_kernel_ids (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (bodyBase b) bodyCode st) (hle : Loaded (endBase b) endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (hload : AccessOk L ⟨.read, kernAddr s, 12⟩)
    (hA : (outPtr M s).toNat + 128 ≤ 2 ^ 64)
    (hout : ∀ i < 128, DataOk L .write ((outPtr M s).toNat + i)) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((outPtr M s).toNat + 4 * l + j) = dwordByte (fillValue M s) j ∧
        dwordByte (fillValue M s) j = M ((kernAddr s).toNat + 8 + j)) ∧
      (∀ x, x < (outPtr M s).toNat ∨ (outPtr M s).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x) := by
  have hw : w0 = {} := waitCounters_eq_of_empty hw0
  subst hw
  have hroom : (({} : WaitCounters).kmcnt.toNat < 30 ∧ ({} : WaitCounters).lgkmcnt.toNat < 62 ∧
      ({} : WaitCounters).vscnt.toNat < 63) := by decide
  have hwait : kmWait.satisfied {} = true := by decide
  -- the body's premises, read on the prologue's exit wave
  have hpc' : (prologueWave s).pc = bodyBase b := by rw [prologueWave_pc, hpc]
  have hload' : AccessOk L ⟨.read, kernAddr (prologueWave s), 12⟩ := by
    rw [kernAddr_prologueWave]; exact hload
  have hv' : ∀ l < 32, (prologueWave s).readCell (.vgpr 0 l) = BitVec.ofNat 32 l := fun l hl => by
    rw [prologueWave_vgpr0]; exact hv l hl
  have hex' : ∀ l < 32, (execOf (prologueWave s)).getLsbD l = true := fun l hl => by
    rw [execOf_prologueWave]; exact hex l hl
  have hA' : (outPtr M (prologueWave s)).toNat + 128 ≤ 2 ^ 64 := by
    rw [outPtr_prologueWave]; exact hA
  have hout' : ∀ i < 128, DataOk L .write ((outPtr M (prologueWave s)).toNat + i) := by
    rw [outPtr_prologueWave]; exact hout
  -- a code byte is not an output byte
  have hcode : ∀ x, L.isCode x = true → x < (outPtr M s).toNat ∨ (outPtr M s).toNat + 128 ≤ x := by
    intro x hx
    by_cases h1 : x < (outPtr M s).toNat
    · exact .inl h1
    by_cases h2 : (outPtr M s).toNat + 128 ≤ x
    · exact .inr h2
    exfalso
    have hd := (hout (x - (outPtr M s).toNat) (by omega)).2
    rw [show (outPtr M s).toNat + (x - (outPtr M s).toNat) = x by omega, hx] at hd
    cases hd
  obtain ⟨t, u, v, -, hJt, hu, -, hrun, -, hvm, huniq⟩ :=
    fill_kernel_reach hrel Pr Pb Pe hJ hpc hlb fun t hJt => by
      obtain ⟨u, hu, hJu, -, hframe⟩ :=
        body_reach_ids hrel Pb hJt hpc' hroom hwait hload' hv' hex' hA' hout'
      refine ⟨u, hu, endPre_of_minv hJu hw0 (loaded_of_code_bytes hle ?_ ?_)⟩
      · rw [hJu.layout, hJ.layout]
      · intro x hx
        rw [hJ.layout] at hx
        rw [hframe x (by rw [outPtr_prologueWave]; exact hcode x hx), hJ.mem]
  -- the body's exit is the one `body_reach_ids` describes
  obtain ⟨u', hu', -, hbytes, hframe⟩ :=
    body_reach_ids hrel Pb hJt hpc' hroom hwait hload' hv' hex' hA' hout'
  have he : Outcome.exit u = Outcome.exit u' := Reach.det hu hu' trivial trivial
  injection he with he
  subst he
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · rw [hvm]
    obtain ⟨h1, h2⟩ := hbytes l hl j hj
    rw [outPtr_prologueWave, fillValue_prologueWave] at h1
    rw [fillValue_prologueWave, kernAddr_prologueWave] at h2
    exact ⟨h1, h2⟩
  · rw [hvm]
    exact hframe x (by rw [outPtr_prologueWave]; exact hx)

end RjLLVM.Fill
