-- SPDX-License-Identifier: MIT
import RjLLVM.LLVM.Add3Kernel
import RjLLVM.LLVM.Add3Lanes.G0
import RjLLVM.LLVM.Add3Lanes.G1
import RjLLVM.LLVM.Add3Lanes.G2
import RjLLVM.LLVM.Add3Lanes.G3
import RjLLVM.LLVM.Add3Lanes.G4
import RjLLVM.LLVM.Add3Lanes.G5
import RjLLVM.LLVM.Add3Lanes.G6
import RjLLVM.LLVM.Add3Lanes.G7

/-!
# `add3_i32`: the kernel's source semantics

`kernel_source`: the 32 work-items of `add3_i32` run one after another in any order, each its
call's only behaviour (`DetHalts`). The buffers `a`, `b`, `c` keep their words `xa`, `xb`, `xc`;
afterwards `d` holds the words `outV xa xb xc` (`d[i] = (b[i] + a[i]) + c[i] mod 2^32`), whatever
it held before. As for `fill_i32`, the work-items share no written data (each writes its own slot
of `d`, reads only `a`, `b`, `c`, which nobody writes), so a race-free SIMT run is any
interleaving of whole work-item runs.
-/

namespace RjLLVM.LLVM.Add3K

open LeanNanoLlvm LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (valByte valBytes wrBytes wrBytes_size wrBytes_get?)

theorem kMem_wf (Bd Ba Bb Bc : BitVec 64) (bd ba bb bc : Array MemByte) (hB : Bases Bd Ba Bb Bc) :
    (kMem Bd Ba Bb Bc bd ba bb bc).WellFormed where
  nextAllocId_pos := by show 1 ≤ 5; decide
  nextAddr_ge := by show 8 ≤ 2 ^ 64 + 1; decide
  objects_wf := by
    intro id mo h
    have pos : ∀ B : BitVec 64, B ≠ 0 → 1 ≤ B.toNat := fun B h0 => by
      rcases Nat.eq_zero_or_pos B.toNat with h' | h'
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h')) h0
      · exact h'
    have hBd := pos _ hB.d0; have hBa := pos _ hB.a0; have hBb := pos _ hB.b0
    have hBc := pos _ hB.c0
    have hd := hB.d; have ha := hB.a; have hb := hB.b; have hc := hB.c
    simp only [kMem, AssocMap.get?_insert] at h
    by_cases h1 : id = 1
    · subst h1; simp at h; subst h
      exact ⟨rfl, by show _ < 5; decide, hBd, by show Bd.toNat + max 1 128 < 2 ^ 64 + 1; omega⟩
    by_cases h2 : id = 2
    · subst h2; simp at h; subst h
      exact ⟨rfl, by show _ < 5; decide, hBa, by show Ba.toNat + max 1 128 < 2 ^ 64 + 1; omega⟩
    by_cases h3 : id = 3
    · subst h3; simp at h; subst h
      exact ⟨rfl, by show _ < 5; decide, hBb, by show Bb.toNat + max 1 128 < 2 ^ 64 + 1; omega⟩
    by_cases h4 : id = 4
    · subst h4; simp at h; subst h
      exact ⟨rfl, by show _ < 5; decide, hBc, by show Bc.toNat + max 1 128 < 2 ^ 64 + 1; omega⟩
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] at h

/-- **One work-item.** -/
theorem lane_detHalts (i : Nat) (hi : i < 32) (Bd Ba Bb Bc : BitVec 64) (bd : Array MemByte)
    (xa xb xc : Fin 32 → BitVec 32) (hB : Bases Bd Ba Bb Bc) :
    DetHalts .void (laneMemK i hi Bd Ba Bb Bc bd xa xb xc)
      (laneCall i Bd Ba Bb Bc bd (bufOf xa) (bufOf xb) (bufOf xc)) := by
  have hwf : ∀ i, Config.WellFormed (laneCall i Bd Ba Bb Bc bd (bufOf xa) (bufOf xb) (bufOf xc)) :=
    fun _ => by
      show MemoryState.WellFormed (kMem Bd Ba Bb Bc bd (bufOf xa) (bufOf xb) (bufOf xc))
      exact kMem_wf _ _ _ _ _ _ _ _ hB
  match i, hi with
  | 0, _ => exact lane_0 _ _ _ _ _ _ _ _ hB (hwf _)
  | 1, _ => exact lane_1 _ _ _ _ _ _ _ _ hB (hwf _)
  | 2, _ => exact lane_2 _ _ _ _ _ _ _ _ hB (hwf _)
  | 3, _ => exact lane_3 _ _ _ _ _ _ _ _ hB (hwf _)
  | 4, _ => exact lane_4 _ _ _ _ _ _ _ _ hB (hwf _)
  | 5, _ => exact lane_5 _ _ _ _ _ _ _ _ hB (hwf _)
  | 6, _ => exact lane_6 _ _ _ _ _ _ _ _ hB (hwf _)
  | 7, _ => exact lane_7 _ _ _ _ _ _ _ _ hB (hwf _)
  | 8, _ => exact lane_8 _ _ _ _ _ _ _ _ hB (hwf _)
  | 9, _ => exact lane_9 _ _ _ _ _ _ _ _ hB (hwf _)
  | 10, _ => exact lane_10 _ _ _ _ _ _ _ _ hB (hwf _)
  | 11, _ => exact lane_11 _ _ _ _ _ _ _ _ hB (hwf _)
  | 12, _ => exact lane_12 _ _ _ _ _ _ _ _ hB (hwf _)
  | 13, _ => exact lane_13 _ _ _ _ _ _ _ _ hB (hwf _)
  | 14, _ => exact lane_14 _ _ _ _ _ _ _ _ hB (hwf _)
  | 15, _ => exact lane_15 _ _ _ _ _ _ _ _ hB (hwf _)
  | 16, _ => exact lane_16 _ _ _ _ _ _ _ _ hB (hwf _)
  | 17, _ => exact lane_17 _ _ _ _ _ _ _ _ hB (hwf _)
  | 18, _ => exact lane_18 _ _ _ _ _ _ _ _ hB (hwf _)
  | 19, _ => exact lane_19 _ _ _ _ _ _ _ _ hB (hwf _)
  | 20, _ => exact lane_20 _ _ _ _ _ _ _ _ hB (hwf _)
  | 21, _ => exact lane_21 _ _ _ _ _ _ _ _ hB (hwf _)
  | 22, _ => exact lane_22 _ _ _ _ _ _ _ _ hB (hwf _)
  | 23, _ => exact lane_23 _ _ _ _ _ _ _ _ hB (hwf _)
  | 24, _ => exact lane_24 _ _ _ _ _ _ _ _ hB (hwf _)
  | 25, _ => exact lane_25 _ _ _ _ _ _ _ _ hB (hwf _)
  | 26, _ => exact lane_26 _ _ _ _ _ _ _ _ hB (hwf _)
  | 27, _ => exact lane_27 _ _ _ _ _ _ _ _ hB (hwf _)
  | 28, _ => exact lane_28 _ _ _ _ _ _ _ _ hB (hwf _)
  | 29, _ => exact lane_29 _ _ _ _ _ _ _ _ hB (hwf _)
  | 30, _ => exact lane_30 _ _ _ _ _ _ _ _ hB (hwf _)
  | 31, _ => exact lane_31 _ _ _ _ _ _ _ _ hB (hwf _)
  | _ + 32, h => exact absurd h (by omega)

/-! ## The kernel -/

/-- The word work-item `n` stores (`0` past the 32 work-items, never used). -/
def outW (xa xb xc : Fin 32 → BitVec 32) (n : Nat) : BitVec 32 :=
  if h : n < 32 then outV xa xb xc ⟨n, h⟩ else 0

/-- Work-item `i`'s call from the memory whose `d` bytes are `b`. -/
def laneCallD (i : Nat) (Bd Ba Bb Bc : BitVec 64) (xa xb xc : Fin 32 → BitVec 32)
    (b : Array MemByte) : Config :=
  laneCall i Bd Ba Bb Bc b (bufOf xa) (bufOf xb) (bufOf xc)

/-- The memory with `d` bytes `b`. -/
abbrev memD (Bd Ba Bb Bc : BitVec 64) (xa xb xc : Fin 32 → BitVec 32) (b : Array MemByte) :
    MemoryState :=
  kMem Bd Ba Bb Bc b (bufOf xa) (bufOf xb) (bufOf xc)

/-- The work-items of the list run one after another, each from the memory the previous one
left, each run its call's only behaviour. -/
inductive SeqRun (Bd Ba Bb Bc : BitVec 64) (xa xb xc : Fin 32 → BitVec 32) :
    List Nat → Array MemByte → Array MemByte → Prop
  | nil (b : Array MemByte) : SeqRun Bd Ba Bb Bc xa xb xc [] b b
  | cons {i : Nat} {is : List Nat} {b b₁ b₂ : Array MemByte} :
      DetHalts .void (memD Bd Ba Bb Bc xa xb xc b₁) (laneCallD i Bd Ba Bb Bc xa xb xc b) →
      SeqRun Bd Ba Bb Bc xa xb xc is b₁ b₂ → SeqRun Bd Ba Bb Bc xa xb xc (i :: is) b b₂

/-- The bytes after the work-items `done`: their slots hold their words, the others `bs`. -/
def DoneBytes (bs : Array MemByte) (f : Nat → BitVec 32) (done : List Nat) (b : Array MemByte) :
    Prop :=
  b.size = bs.size ∧ ∀ n, b[n]? = if n / 4 ∈ done ∧ n < bs.size then some (valByte (f (n / 4)) (n % 4))
    else bs[n]?

theorem valBytes_getD (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (valBytes v).getD k MemByte.poison = valByte v k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem DoneBytes.step {bs b : Array MemByte} {f : Nat → BitVec 32} {done : List Nat} {i : Nat}
    (h : DoneBytes bs f done b) :
    DoneBytes bs f (i :: done) (wrBytes b (4 * i) (valBytes (f i))) := by
  obtain ⟨hs, hg⟩ := h
  refine ⟨by rw [wrBytes_size, hs], fun n => ?_⟩
  rw [wrBytes_get?, hs, hg n]
  have hsz : (valBytes (f i)).size = 4 := rfl
  rw [hsz]
  by_cases hin : 4 * i ≤ n ∧ n < 4 * i + 4 ∧ n < bs.size
  · have hni : n / 4 = i := by omega
    rw [if_pos hin, if_pos ⟨by simp [hni], hin.2.2⟩, valBytes_getD _ _ (by omega), hni]
    congr 2
    omega
  · rw [if_neg hin]
    by_cases hd : n / 4 ∈ done ∧ n < bs.size
    · rw [if_pos hd, if_pos ⟨List.mem_cons_of_mem _ hd.1, hd.2⟩]
    · rw [if_neg hd, if_neg]
      rintro ⟨hm, hn⟩
      rcases List.mem_cons.1 hm with he | he
      · exact hin ⟨by omega, by omega, hn⟩
      · exact hd ⟨he, hn⟩

theorem seqRun_of (Bd Ba Bb Bc : BitVec 64) (xa xb xc : Fin 32 → BitVec 32) (bs : Array MemByte)
    (hB : Bases Bd Ba Bb Bc) :
    ∀ (is done : List Nat) (b : Array MemByte), (∀ i ∈ is, i < 32) →
      DoneBytes bs (outW xa xb xc) done b →
      ∃ b', DoneBytes bs (outW xa xb xc) (is ++ done) b' ∧ SeqRun Bd Ba Bb Bc xa xb xc is b b'
  | [], done, b, _, h => ⟨b, h, .nil _⟩
  | i :: is, done, b, hi, h => by
    have hi0 := hi i List.mem_cons_self
    obtain ⟨b', hb', hr⟩ := seqRun_of Bd Ba Bb Bc xa xb xc bs hB is (i :: done)
      (wrBytes b (4 * i) (valBytes (outW xa xb xc i)))
      (fun j hj => hi j (List.mem_cons_of_mem _ hj)) h.step
    have hl := lane_detHalts i hi0 Bd Ba Bb Bc b xa xb xc hB
    have hw : outW xa xb xc i = outV xa xb xc ⟨i, hi0⟩ := by simp [outW, hi0]
    rw [hw] at hr
    refine ⟨b', ?_, .cons hl hr⟩
    obtain ⟨hs, hg⟩ := hb'
    refine ⟨hs, fun n => by rw [hg n]; simp [List.mem_append, List.mem_cons, or_left_comm]⟩

/-- **The kernel's source semantics.** For every order of the 32 work-items, the sequential run
from any initial `d` content `bd` (128 bytes) ends with `d = bufOf (outV xa xb xc)`; `a`, `b`, `c`
keep their words (`SeqRun` fixes them). -/
theorem kernel_source (Bd Ba Bb Bc : BitVec 64) (xa xb xc : Fin 32 → BitVec 32)
    (bd : Array MemByte) (hbd : bd.size = 128) (hB : Bases Bd Ba Bb Bc) (order : List Nat)
    (hperm : order.Perm (List.range 32)) :
    SeqRun Bd Ba Bb Bc xa xb xc order bd (bufOf (outV xa xb xc)) := by
  obtain ⟨b', ⟨hs, hg⟩, hr⟩ := seqRun_of Bd Ba Bb Bc xa xb xc bd hB order [] bd
    (fun i hi => List.mem_range.1 (hperm.subset hi)) ⟨rfl, fun n => by simp⟩
  have : b' = bufOf (outV xa xb xc) := by
    apply Array.ext_getElem?
    intro n
    rw [hg n, List.append_nil, hbd]
    by_cases hn : n < 128
    · rw [if_pos ⟨hperm.mem_iff.2 (List.mem_range.2 (by omega)), hn⟩]
      simp [bufOf, hn, outW, show n / 4 < 32 by omega]
    · rw [if_neg (fun h => hn h.2)]
      have : bd[n]? = none := by simp; omega
      rw [this]; simp [bufOf]; omega
  rw [← this]; exact hr

/-- Final memories are unique per order. -/
theorem SeqRun.unique {Bd Ba Bb Bc : BitVec 64} {xa xb xc : Fin 32 → BitVec 32} :
    ∀ {is : List Nat} {b b₂ b₂' : Array MemByte},
      SeqRun Bd Ba Bb Bc xa xb xc is b b₂ → SeqRun Bd Ba Bb Bc xa xb xc is b b₂' → b₂ = b₂'
  | [], _, _, _, .nil _, .nil _ => rfl
  | _ :: _, _, _, _, .cons h₁ r₁, .cons h₁' r₁' => by
    obtain ⟨-, -, hm⟩ := h₁.terminates_unique h₁'.terminates
    have : _ := congrArg (fun m : MemoryState => (m.objects.get? 1).map MemoryObject.bytes) hm
    simp [memD, kMem, AssocMap.get?_insert, bufObj] at this
    subst this
    exact SeqRun.unique r₁ r₁'

end RjLLVM.LLVM.Add3K
