-- SPDX-License-Identifier: MIT
import RjLLVM.ISA.Add3Edges
import RjLLVM.ISA.Add3Body
import RjLLVM.ISA.FillKernel

/-!
# `add3_i32`: the kernel run from the entry state to the halt

`add3_kernel_ids` closes `add3_kernel_reach` with the body run `body_reach_ids`. The result is
stated on the entry state: the wave `s` (with the inputs' clocks) and the bytes `M`.

* The kernarg holds four 64-bit pointers: `argPtr M s 0` (the output `d`), `argPtr M s 1`,
  `argPtr M s 2`, `argPtr M s 3` (the inputs `a`, `b`, `c`), at `kernAddr s + 8 i`.
* The prologue keeps `s[0:1]`, `v0` and EXEC (`RjLLVM.Fill.prologueWave_sgpr`,
  `RjLLVM.Fill.prologueWave_vgpr0`, `RjLLVM.Fill.execOf_prologueWave`), so the kernarg address
  and the four pointers the body reads are those of the entry wave (`argPtr_prologueWave`).
* The end code stays loaded across the body (`loaded_of_code_bytes`): the body writes only the
  128 output bytes, which are data bytes, and the code bytes are on code pages.
* `w0.empty` gives the counter room and the satisfied `s_wait_kmcnt 0` and `s_wait_loadcnt 0`
  of `body_reach_ids`, and the empty counters `s_endpgm` needs at the body exit.

`add3_kernel_hw` states the output in the operand order of the hardware
(`v_add3_u32 v1, v2, v1, v3`: `b + a + c`); `add3_kernel_ids` states it in the order of the
source (`a + b + c`), by commutativity of the 32-bit addition.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Add3Kernel

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Examples.Cdna5 (Ready execOf)
open RjIsa.Logic.Cdna5.MemLift (MInv AccessOk Bytes wordOf)
open RjIsa.Verify.MachineMem (DataOk)
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (prologueWave dwordByte EndPre endPre_of_minv waitCounters_eq_of_empty
  prologueWave_pc prologueWave_vgpr0 execOf_prologueWave kernAddr_prologueWave)

-- The launch's register counts: `add3_i32`'s descriptor gives those of `fill_i32` (`fillRegs`:
-- 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## What the prologue keeps -/

theorem argPtr_prologueWave (M : Bytes) (s : WaveState cfg) (i : Nat) :
    argPtr M (prologueWave s) i = argPtr M s i := by
  simp only [argPtr, kernAddr, kernAddr_prologueWave]

/-! ## The kernel -/

/-- **The `add3_i32` kernel, in the operand order of the hardware.** As `add3_kernel_ids`, with
the output dword of lane `l` stated as `v_add3_u32 v1, v2, v1, v3` computes it: the `b` dword
plus the `a` dword plus the `c` dword. -/
theorem add3_kernel_hw (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (bodyBase b) bodyCode st) (hle : Loaded (endBase b) endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (hload : AccessOk L ⟨.read, kernAddr s, 32⟩)
    (hout : AccessOk L ⟨.write, argPtr M s 0, 128⟩)
    (hin : ∀ i, 1 ≤ i → i < 4 → AccessOk L ⟨.read, argPtr M s i, 128⟩) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((argPtr M s 0).toNat + 4 * l + j) =
          dwordByte (wordOf M ((argPtr M s 2).toNat + 4 * l) +
            wordOf M ((argPtr M s 1).toNat + 4 * l) + wordOf M ((argPtr M s 3).toNat + 4 * l)) j) ∧
      (∀ x, x < (argPtr M s 0).toNat ∨ (argPtr M s 0).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x) := by
  have hw : w0 = {} := waitCounters_eq_of_empty hw0
  subst hw
  have hroom : (({} : WaitCounters).kmcnt.toNat < 30 ∧ ({} : WaitCounters).lgkmcnt.toNat < 62 ∧
      ({} : WaitCounters).vmcnt.toNat < 63 ∧ ({} : WaitCounters).vscnt.toNat < 63) := by decide
  have hwk : kmWait.satisfied {} = true := by decide
  have hwl : lcWait.satisfied {} = true := by decide
  have hA : ∀ i < 4, (argPtr M s i).toNat + 128 ≤ 2 ^ 64 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact hout.1
    · exact (hin i h hi).1
  -- the body's premises, read on the prologue's exit wave
  have hpc' : (prologueWave s).pc = bodyBase b := by rw [prologueWave_pc, hpc]; rfl
  have hload' : AccessOk L ⟨.read, kernAddr (prologueWave s), 32⟩ := by
    rw [kernAddr, kernAddr_prologueWave]; exact hload
  have hv' : ∀ l < 32, (prologueWave s).readCell (.vgpr 0 l) = BitVec.ofNat 32 l := fun l hl => by
    rw [prologueWave_vgpr0]; exact hv l hl
  have hex' : ∀ l < 32, (execOf (prologueWave s)).getLsbD l = true := fun l hl => by
    rw [execOf_prologueWave]; exact hex l hl
  have hA' : ∀ i < 4, (argPtr M (prologueWave s) i).toNat + 128 ≤ 2 ^ 64 := fun i hi => by
    rw [argPtr_prologueWave]; exact hA i hi
  have hin' : ∀ i, 1 ≤ i → i < 4 → ∀ x < 128,
      DataOk L .read ((argPtr M (prologueWave s) i).toNat + x) := fun i h1 h2 => by
    rw [argPtr_prologueWave]; exact (hin i h1 h2).2
  have hout' : ∀ x < 128, DataOk L .write ((argPtr M (prologueWave s) 0).toNat + x) := by
    rw [argPtr_prologueWave]; exact hout.2
  -- a code byte is not an output byte
  have hcode : ∀ x, L.isCode x = true →
      x < (argPtr M s 0).toNat ∨ (argPtr M s 0).toNat + 128 ≤ x := by
    intro x hx
    by_cases h1 : x < (argPtr M s 0).toNat
    · exact .inl h1
    by_cases h2 : (argPtr M s 0).toNat + 128 ≤ x
    · exact .inr h2
    exfalso
    have hd := (hout.2 (x - (argPtr M s 0).toNat) (show _ < 128 by omega)).2
    rw [show (argPtr M s 0).toNat + (x - (argPtr M s 0).toNat) = x by omega, hx] at hd
    cases hd
  obtain ⟨t, u, v, -, hJt, hu, -, hrun, -, hvm, huniq⟩ :=
    add3_kernel_reach hrel Pr Pb Pe hJ hpc hlb fun t hJt => by
      obtain ⟨u, hu, hJu, -, hframe⟩ :=
        body_reach_ids hrel Pb hJt hpc' hroom hwk hwl hload' hv' hex' hA' hin' hout'
      refine ⟨u, hu, endPre_of_minv hJu hw0 (loaded_of_code_bytes hle ?_ ?_)⟩
      · rw [hJu.layout, hJ.layout]
      · intro x hx
        rw [hJ.layout] at hx
        rw [hframe x (by rw [argPtr_prologueWave]; exact hcode x hx), hJ.mem]
  -- the body's exit is the one `body_reach_ids` describes
  obtain ⟨u', hu', -, hbytes, hframe⟩ :=
    body_reach_ids hrel Pb hJt hpc' hroom hwk hwl hload' hv' hex' hA' hin' hout'
  have he : Outcome.exit u = Outcome.exit u' := Reach.det hu hu' trivial trivial
  injection he with he
  subst he
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, fun x hx => ?_⟩
  · rw [hvm, ← argPtr_prologueWave M s 0, hbytes l hl j hj, sumHw_eq,
      inWord_ids hv' (hA' 2 (by decide)) hl, inWord_ids hv' (hA' 1 (by decide)) hl,
      inWord_ids hv' (hA' 3 (by decide)) hl, argPtr_prologueWave, argPtr_prologueWave,
      argPtr_prologueWave]
  · rw [hvm]
    exact hframe x (by rw [argPtr_prologueWave]; exact hx)

/-- **The `add3_i32` kernel, from the entry state to the halt.** From a state `st` at the kernel
entry `b` that meets the run invariant of the prologue (wave `s` with the inputs' clocks,
bytes `M`, counters `w0` all zero, layout `L`), with the body and end code loaded at their
bases, `v0[l] = l` and EXEC holding lanes 0-31, the 32 kernarg bytes readable, the 128 bytes at
the output pointer `d = argPtr M s 0` below `2^64` and writable data, the 128 bytes at each input
pointer `a, b, c = argPtr M s 1, 2, 3` below `2^64` and readable data, and the four 128-byte
buffers pairwise disjoint, the machine run with no exit test halts in `v`, its only finished
outcome, and

* byte `j < 4` of each slot `l < 32` at `d + 4 l` is byte `j` (little-endian) of the 32-bit sum
  `wordOf M (a + 4 l) + wordOf M (b + 4 l) + wordOf M (c + 4 l)` of the entry bytes;
* every byte outside `[d, d + 128)` is the entry byte.

`kernAddr s` is `s[0:1]` of the entry wave with the low two bits cleared
(`RjLLVM.Fill.kernAddr_eq`), `argPtr M s i` the 64-bit pointer at `kernAddr s + 8 i`.

The disjointness `_hdisj` is the contract of the source kernel: it makes the loads' bytes the
entry bytes in every order of the accesses. The machine run issues the three loads before the
store, so the proof does not need it. -/
theorem add3_kernel_ids (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {w0 : WaitCounters}
    {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    (Pr Pb Pe : Isa.cdna5.State cfg → Prop)
    (hJ : MInv inp b prologueCode w0 L st s M) (hpc : s.pc = b)
    (hlb : Loaded (bodyBase b) bodyCode st) (hle : Loaded (endBase b) endCode st)
    (hw0 : w0.empty = true)
    (hv : ∀ l < 32, s.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)
    (hex : ∀ l < 32, (execOf s).getLsbD l = true)
    (hload : AccessOk L ⟨.read, kernAddr s, 32⟩)
    (hout : AccessOk L ⟨.write, argPtr M s 0, 128⟩)
    (hin : ∀ i, 1 ≤ i → i < 4 → AccessOk L ⟨.read, argPtr M s i, 128⟩)
    (_hdisj : ∀ i < 4, ∀ j < 4, i ≠ j →
      (argPtr M s i).toNat + 128 ≤ (argPtr M s j).toNat ∨
        (argPtr M s j).toNat + 128 ≤ (argPtr M s i).toNat) :
    ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
      (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
      (∀ l < 32, ∀ j < 4,
        v.cu.mem.vm.mem.get ((argPtr M s 0).toNat + 4 * l + j) =
          dwordByte (wordOf M ((argPtr M s 1).toNat + 4 * l) +
            wordOf M ((argPtr M s 2).toNat + 4 * l) + wordOf M ((argPtr M s 3).toNat + 4 * l)) j) ∧
      (∀ x, x < (argPtr M s 0).toNat ∨ (argPtr M s 0).toNat + 128 ≤ x →
        v.cu.mem.vm.mem.get x = M x) := by
  obtain ⟨v, hrun, huniq, hbytes, hframe⟩ :=
    add3_kernel_hw hrel Pr Pb Pe hJ hpc hlb hle hw0 hv hex hload hout hin
  refine ⟨v, hrun, huniq, fun l hl j hj => ?_, hframe⟩
  rw [hbytes l hl j hj, BitVec.add_comm (wordOf M ((argPtr M s 2).toNat + 4 * l))]

end RjLLVM.Add3Kernel
