-- SPDX-License-Identifier: MIT
-- Candidate for upstream lean-rj-isa.
import RjIsa.Logic.Cdna5.Lift.LaunchBuffers

/-!
# Launch images: bytes and code pages for any list of segments

`RjIsa.Logic.Cdna5.Lift.LaunchImage` states the byte of an image one `Array.push` at a time. For a launch
with any number of buffers these lemmas state it for the whole segment array:

* `byte_of_unique`: when every segment that covers `a` has base `A` and bytes `b` (and one
  does), the byte at `a` is byte `a - A` of `b`;
* `byte_of_none`: when no segment covers `a`, the byte is 0;
* `byte_append_of_not`: segments appended after the code segments that do not cover `a` do not
  change the byte at `a`;
* `codePages_append_noncode`: segments that are not code add no code page;
* `mem_bufferSegs`, `exists_bufferSegs`: the buffer segments of a list are its pairs.
-/

namespace RjLLVM.Gen

open RjIsa RjIsa.Launch RjIsa.Logic.Cdna5.Lift

/-- The search predicate of `LaunchImage.byte`. -/
def coversB (a : Nat) (s : Segment) : Bool := s.base ≤ a && a < s.base + s.bytes.size

theorem coversB_iff {a : Nat} {s : Segment} : coversB a s = true ↔ Covers s a := by
  simp [coversB, Covers]

theorem byte_eq_findRev (segs : Array Segment) (a : Nat) :
    ({ segments := segs } : LaunchImage).byte a =
      match segs.findRev? (coversB a) with
      | some s => BitVec.ofNat 8 (byteAt s.bytes (a - s.base))
      | none => 0 := rfl

theorem findRev?_some {segs : Array Segment} {a : Nat} {s : Segment}
    (h : segs.findRev? (coversB a) = some s) : s ∈ segs ∧ Covers s a := by
  rw [Array.findRev?_eq_find?_reverse] at h
  exact ⟨Array.mem_reverse.mp (Array.mem_of_find?_eq_some h), coversB_iff.mp (Array.find?_some h)⟩

theorem findRev?_none {segs : Array Segment} {a : Nat} (h : ∀ s ∈ segs, ¬ Covers s a) :
    segs.findRev? (coversB a) = none := by
  rw [Array.findRev?_eq_find?_reverse, Array.find?_eq_none]
  intro s hs hc
  exact h s (Array.mem_reverse.mp hs) (coversB_iff.mp hc)

/-- The byte at `a` when every segment that covers it has base `A` and bytes `b`. -/
theorem byte_of_unique {segs : Array Segment} {a A : Nat} {b : ByteArray}
    (hex : ∃ s ∈ segs, Covers s a) (hu : ∀ s ∈ segs, Covers s a → s.base = A ∧ s.bytes = b) :
    ({ segments := segs } : LaunchImage).byte a = BitVec.ofNat 8 (byteAt b (a - A)) := by
  rw [byte_eq_findRev]
  cases hf : segs.findRev? (coversB a) with
  | none =>
    obtain ⟨s, hs, hc⟩ := hex
    rw [Array.findRev?_eq_find?_reverse, Array.find?_eq_none] at hf
    exact absurd (coversB_iff.mpr hc) (hf s (Array.mem_reverse.mpr hs))
  | some s =>
    obtain ⟨hs, hc⟩ := findRev?_some hf
    obtain ⟨h1, h2⟩ := hu s hs hc
    simp only [h1, h2]

/-- The byte at `a` when no segment covers it. -/
theorem byte_of_none {segs : Array Segment} {a : Nat} (h : ∀ s ∈ segs, ¬ Covers s a) :
    ({ segments := segs } : LaunchImage).byte a = 0 := by
  rw [byte_eq_findRev, findRev?_none h]

/-- Segments written after `segs` that do not cover `a` do not change the byte at `a`. -/
theorem byte_append_of_not (segs more : Array Segment) {a : Nat}
    (h : ∀ s ∈ more, ¬ Covers s a) :
    ({ segments := segs ++ more } : LaunchImage).byte a =
      ({ segments := segs } : LaunchImage).byte a := by
  rw [byte_eq_findRev, byte_eq_findRev]
  have : (segs ++ more).findRev? (coversB a) = segs.findRev? (coversB a) := by
    rw [Array.findRev?_eq_find?_reverse, Array.findRev?_eq_find?_reverse, Array.reverse_append,
      Array.find?_append, Array.find?_eq_none.mpr]
    · simp
    · intro s hs hc
      exact h s (Array.mem_reverse.mp hs) (coversB_iff.mp hc)
  rw [this]

/-! ## Code pages -/

theorem foldl_codePages_noncode (l : List Segment) (h : ∀ s ∈ l, s.code = false) (acc : List Nat) :
    l.foldl (fun acc s =>
      if !s.code || s.size == 0 then acc
      else
        let first := s.base / LaunchImage.pageBytes
        let last := (s.base + s.size - 1) / LaunchImage.pageBytes
        acc ++ ((List.range (last - first + 1)).map fun k => (first + k) * LaunchImage.pageBytes).filter
          (!acc.contains ·)) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons s l ih =>
    simp only [List.foldl_cons]
    rw [h s (by simp)]
    simp only [Bool.not_false, Bool.true_or, ite_true]
    exact ih (fun s hs => h s (by simp [hs])) acc

theorem codePages_append_noncode (segs more : Array Segment) (h : ∀ s ∈ more, s.code = false) :
    ({ segments := segs ++ more } : LaunchImage).codePages =
      ({ segments := segs } : LaunchImage).codePages := by
  simp only [LaunchImage.codePages, Array.toList_append, List.foldl_append]
  exact foldl_codePages_noncode _ (fun s hs => h s (by simpa using hs)) _

/-! ## Buffer segments -/

theorem mem_bufferSegs {bl : List (Nat × ByteArray)} {s : Segment} (h : s ∈ bufferSegs bl) :
    (s.base, s.bytes) ∈ bl ∧ s.code = false := by
  simp only [bufferSegs, Array.mem_map] at h
  obtain ⟨⟨⟨a, b⟩, k⟩, hk, rfl⟩ := h
  have := Array.mem_zipIdx_iff_getElem?.mp hk
  simp only [List.getElem?_toArray] at this
  exact ⟨List.mem_of_getElem? this, rfl⟩

theorem exists_bufferSegs {bl : List (Nat × ByteArray)} {a : Nat} {b : ByteArray}
    (h : (a, b) ∈ bl) : ∃ s ∈ bufferSegs bl, s.base = a ∧ s.bytes = b := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  refine ⟨bufferSegAt i a b, ?_, rfl, rfl⟩
  simp only [bufferSegs, Array.mem_map]
  refine ⟨((a, b), i), Array.mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩
  simp only [List.getElem?_toArray]
  rw [List.getElem?_eq_getElem hi, he]

end RjLLVM.Gen
