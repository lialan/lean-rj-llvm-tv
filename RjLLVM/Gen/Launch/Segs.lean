-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Launch.Image
import RjLLVM.Gen.Launch.Dispatch

/-!
# Code segments as file ranges

`loadToMemory` writes each PT_LOAD as a segment whose bytes are a slice of the code object
(`ByteArray.extract`). The kernel evaluates `extract` by pushing one byte at a time onto a list,
so a check that reads the image of the code segments byte by byte is slow (minutes for the
descriptor and the text of one kernel). This file states the code segments by their file ranges
instead and reads the code object itself:

* `SegSpec`: one PT_LOAD (file offset, virtual address, file and memory sizes, the code flag);
  `segsOf B specs` is the array `loadToMemory` writes for it at `ewCodeBase`;
* `fileByte B specs x`: the byte of the file that the first range covering `x` maps there,
  0 when no range covers `x`;
* `specsOk B specs`: every range lies in `B` and in the code window `[ewCodeBase, ewCodeEnd)`,
  and no two ranges meet. Then the image of `segsOf B specs` has `fileByte B specs x` at every
  `x` (`segsImage_byte`).
-/

namespace RjLLVM.Gen

open RjIsa RjIsa.Launch RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift

/-- The end of the code window (`RjLLVM.Gen.ewInputs`). -/
def ewCodeEnd : Nat := 0x20000

/-- One PT_LOAD: file bytes `[off, off + filesz)` at virtual address `vaddr`, `memsz` bytes
mapped, executable when `code`. -/
structure SegSpec where
  off : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  code : Bool
  deriving DecidableEq, Repr

/-- The segment `loadToMemory` writes for PT_LOAD `k`. -/
def SegSpec.toSeg (B : ByteArray) (k : Nat) (sp : SegSpec) : Segment :=
  { name := s!"PT_LOAD[{k}]", base := ewCodeBase + sp.vaddr,
    bytes := if sp.filesz == 0 then .empty else slice B sp.off sp.filesz, size := sp.memsz,
    perm := { executable := true }, code := sp.code }

/-- The code segments of the PT_LOADs `specs`. -/
def segsOf (B : ByteArray) (specs : List SegSpec) : Array Segment :=
  (specs.zipIdx.map fun (sp, k) => sp.toSeg B k).toArray

/-- The range of `sp` covers `x`. -/
def SegSpec.covers (x : Nat) (sp : SegSpec) : Bool :=
  ewCodeBase + sp.vaddr ≤ x && x < ewCodeBase + sp.vaddr + sp.filesz

/-- The file byte at `x`. -/
def fileByte (B : ByteArray) (specs : List SegSpec) (x : Nat) : Nat :=
  match specs.find? (SegSpec.covers x) with
  | some sp => byteAt B (sp.off + (x - (ewCodeBase + sp.vaddr)))
  | none => 0

/-- Two ranges do not meet. -/
def SegSpec.apart (a b : SegSpec) : Bool :=
  ewCodeBase + a.vaddr + a.filesz ≤ ewCodeBase + b.vaddr ||
    ewCodeBase + b.vaddr + b.filesz ≤ ewCodeBase + a.vaddr

/-- No two ranges of the list meet. -/
def SegSpec.allApart : List SegSpec → Bool
  | [] => true
  | a :: t => t.all (SegSpec.apart a) && SegSpec.allApart t

/-- Every range lies in `B` and in the code window; no two ranges meet. -/
def specsOk (B : ByteArray) (specs : List SegSpec) : Bool :=
  specs.all (fun sp => sp.off + sp.filesz ≤ B.size &&
    ewCodeBase + sp.vaddr + sp.filesz ≤ ewCodeEnd) && SegSpec.allApart specs

theorem toSeg_size {B : ByteArray} {k : Nat} {sp : SegSpec} (h : sp.off + sp.filesz ≤ B.size) :
    (sp.toSeg B k).bytes.size = sp.filesz := by
  unfold SegSpec.toSeg
  by_cases h0 : sp.filesz = 0
  · simp [h0]
  · simp only [beq_iff_eq, h0, ite_false]
    exact slice_size h

theorem mem_segsOf {B : ByteArray} {specs : List SegSpec} {s : Segment} (h : s ∈ segsOf B specs) :
    ∃ sp ∈ specs, ∃ k, s = sp.toSeg B k := by
  simp only [segsOf, List.mem_toArray, List.mem_map] at h
  obtain ⟨⟨sp, k⟩, hk, rfl⟩ := h
  exact ⟨sp, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hk), k, rfl⟩

theorem exists_segsOf {B : ByteArray} {specs : List SegSpec} {sp : SegSpec} (h : sp ∈ specs) :
    ∃ k, sp.toSeg B k ∈ segsOf B specs := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  refine ⟨i, ?_⟩
  simp only [segsOf, List.mem_toArray, List.mem_map]
  refine ⟨(sp, i), List.mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩
  rw [List.getElem?_eq_getElem hi, he]

theorem allApart_unique {l : List SegSpec} (h : SegSpec.allApart l = true) {x : Nat}
    {a b : SegSpec} (ha : a ∈ l) (hb : b ∈ l) (hxa : a.covers x = true)
    (hxb : b.covers x = true) : a = b := by
  have sep : ∀ c d : SegSpec, c.covers x = true → d.covers x = true → c.apart d = false :=
    fun c d hc hd => by
      simp only [SegSpec.covers, Bool.and_eq_true, decide_eq_true_eq] at hc hd
      simp only [SegSpec.apart, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
  induction l with
  | nil => simp at ha
  | cons c t ih =>
    simp only [SegSpec.allApart, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · have := h.1 b hb'
        rw [sep _ _ hxa hxb] at this
        exact absurd this (by decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · have := h.1 a ha'
        rw [sep _ _ hxb hxa] at this
        exact absurd this (by decide)
      · exact ih h.2 ha' hb'

/-- Under `specsOk`, the image of the code segments is the file through the ranges. -/
theorem segsImage_byte {B : ByteArray} {specs : List SegSpec} (h : specsOk B specs = true)
    (x : Nat) :
    ({ segments := segsOf B specs } : LaunchImage).byte x = BitVec.ofNat 8 (fileByte B specs x) := by
  simp only [specsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hin, hap⟩ := h
  have hcov : ∀ sp ∈ specs, ∀ k, Covers (sp.toSeg B k) x ↔ sp.covers x = true := by
    intro sp hsp k
    rw [Covers, toSeg_size (hin sp hsp).1]
    simp [SegSpec.covers, SegSpec.toSeg]
  unfold fileByte
  cases hf : specs.find? (SegSpec.covers x) with
  | none =>
    rw [byte_of_none]
    · rfl
    intro s hs hc
    obtain ⟨sp, hsp, k, rfl⟩ := mem_segsOf hs
    have := List.find?_eq_none.mp hf sp hsp
    exact this ((hcov sp hsp k).mp hc)
  | some sp =>
    have hsp := List.mem_of_find?_eq_some hf
    have hc := List.find?_some hf
    obtain ⟨k, hk⟩ := exists_segsOf (B := B) hsp
    rw [byte_of_unique (A := ewCodeBase + sp.vaddr) (b := sp.toSeg B k |>.bytes)
      ⟨_, hk, (hcov sp hsp k).mpr hc⟩ ?_]
    · simp only [SegSpec.covers, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hs := toSeg_size (k := k) (hin sp hsp).1
      by_cases h0 : sp.filesz = 0
      · omega
      · simp only [SegSpec.toSeg, beq_iff_eq, h0, ite_false]
        rw [byteAt_slice (by omega) (hin sp hsp).1]
    · intro s hs hcs
      obtain ⟨sp', hsp', k', rfl⟩ := mem_segsOf hs
      have := allApart_unique hap hsp' hsp ((hcov sp' hsp' k').mp hcs) hc
      subst this
      exact ⟨rfl, by simp [SegSpec.toSeg]⟩

/-- Under `specsOk`, every code segment's bytes lie in the code window. -/
theorem segsOf_in {B : ByteArray} {specs : List SegSpec} (h : specsOk B specs = true)
    {s : Segment} (hs : s ∈ segsOf B specs) :
    ewCodeBase ≤ s.base ∧ s.base + s.bytes.size ≤ ewCodeEnd := by
  simp only [specsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨sp, hsp, k, rfl⟩ := mem_segsOf hs
  rw [toSeg_size (h.1 sp hsp).1]
  have := (h.1 sp hsp).2
  simp only [SegSpec.toSeg]
  omega

end RjLLVM.Gen
