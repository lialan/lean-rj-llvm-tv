-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.Examples

/-!
# Regressions of the checked-sync layer (PR 04)

* The access check rejects what a comparison of final memories accepts: a 4-byte write to a
  read buffer (`write_to_read_buffer_not_permitted`), even if it writes back the old value; a
  read of a byte outside every window (`read_outside_not_permitted`); an atomic access
  (`atomic_not_permitted`). A write to the output buffer is permitted
  (`write_to_output_permitted`).
* The checked-sync theorems of the three hand-written certificates are stated for any full
  source behaviour and any proof of the PR 03 bundle (`fill_checked_sync_type`, …).
* A full source that is not defined gives no strict result, whatever the projection proves
  (`no_strict_of_undefined_full`).
-/

namespace RjLLVMTest.CheckedSync

open RjLLVM RjLLVM.Gen RjLLVM.Refinement RjLLVM.Refinement.TV3
open RjIsa.Logic.Cdna5.MemLift (DataAccess)

/-- Two pointer parameters: the output `0` and the read buffer `1`, at `satBases`. -/
def ps : List Param := [.ptr, .ptr]

theorem write_to_output_permitted :
    Permitted ps satBases 0 ⟨.write, BitVec.ofNat 64 (satBases 0 + 4), 4⟩ := by
  refine ⟨by decide, fun j hj => ?_⟩
  show satBases 0 ≤ _ ∧ _ < satBases 0 + 128
  simp only [satBases, BitVec.toNat_ofNat] at hj ⊢
  omega

theorem write_to_read_buffer_not_permitted :
    ¬ Permitted ps satBases 0 ⟨.write, BitVec.ofNat 64 (satBases 1), 4⟩ := by
  rintro ⟨-, h⟩
  have h0 := h 0 (by decide)
  simp only [ByteOk, WriteOk, satBases, BitVec.toNat_ofNat] at h0
  omega

theorem read_outside_not_permitted :
    ¬ Permitted ps satBases 0 ⟨.read, BitVec.ofNat 64 0x2000000, 4⟩ := by
  rintro ⟨-, h⟩
  have h0 := h 0 (by decide)
  simp only [ByteOk, ReadOk, satBases, ewKargAddr, BitVec.toNat_ofNat] at h0
  rcases h0 with h0 | ⟨k, hk, -, h1, h2⟩
  · omega
  · have hk' : k < 2 := by
      have := lt_of_isPtrAt hk
      simpa [ps] using this
    omega

theorem atomic_not_permitted (a : BitVec 64) :
    ¬ Permitted ps satBases 0 ⟨.atomic, a, 4⟩ := by
  rintro ⟨-, h⟩
  exact h 0 (Nat.zero_lt_succ 3)

/-- A full source that is not defined gives no strict result. -/
theorem no_strict_of_undefined_full {I O σ : Type} {C : Contract I} {Full : Beh I (Result O)}
    {T : Sys I σ O} (hF : ¬ SourceDefined C.holds Full) : ¬ Strict C Full T :=
  Strict.not_of_not_defined hF

open RjLLVM.Gen.Source.Examples in
theorem fill_checked_sync_type {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC fill_i32_spec)
      (ewSrc fill_i32_def fill_i32_dl fill_i32_spec Examples.FillI32.F).beh Full) :
    EWCheckedSync fill_i32_def fill_i32_dl Kernels.FillI32.hsaco "fill_i32" fill_i32_spec
      Examples.FillI32.F Full :=
  Examples.FillI32.checked_sync hF

open RjLLVM.Gen.Source.Examples in
theorem add3_checked_sync_type {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC add3_i32_spec)
      (ewSrc add3_i32_def add3_i32_dl add3_i32_spec Examples.Add3I32.F).beh Full) :
    EWCheckedSync add3_i32_def add3_i32_dl Kernels.Add3I32.hsaco "add3_i32" add3_i32_spec
      Examples.Add3I32.F Full :=
  Examples.Add3I32.checked_sync hF

open RjLLVM.Gen.Source.Examples in
theorem add3O0_checked_sync_type {Full : Beh EWIn (Result Obs)}
    (hF : SourceFidelity (ewC add3_i32_spec)
      (ewSrc add3_i32_def add3_i32_dl add3_i32_spec Examples.Add3I32O0.F).beh Full) :
    EWCheckedSync add3_i32_def add3_i32_dl Kernels.Add3I32O0.hsaco "add3_i32" add3_i32_spec
      Examples.Add3I32O0.F Full :=
  Examples.Add3I32O0.checked_sync hF

end RjLLVMTest.CheckedSync
