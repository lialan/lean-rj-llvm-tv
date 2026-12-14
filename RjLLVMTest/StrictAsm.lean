-- SPDX-License-Identifier: MIT
import RjLLVM.Refinement.AsmExamples

/-!
# Regressions of the certificate type `StrictAsm`

* The registry theorems have the `StrictAsm` type of their source and instruction words
  (`fill_i32`, `add3_i32` at `-O3` and `-O0`); the `-O0` and `-O3` theorems are about different
  words (`add3_O0_O3_code_differ`).
* A certificate is about the model of the library (`no_other_model`).
* The contract descriptor is bound to the source: `fill_i32` with a `read` buffer has no proof,
  in any profile (`fill_wrong_access`).
* The words are bound to the claim: words without the common prologue and `s_endpgm` have no
  proof, in any profile (`no_prologue_no_proof`).
* The entry assumption is satisfiable for the registry words (`fill_entry_sat`).
-/

set_option maxRecDepth 100000

namespace RjLLVMTest.StrictAsm

open RjLLVM.Gen RjLLVM.Gen.Source RjLLVM.Gen.Source.Examples RjLLVM.Strict

example : StrictAsm ⟨fill_i32_src, fill_i32_def, fill_i32_dl⟩ AsmExamples.FillI32.code "fill_i32"
    AsmExamples.FillI32.contract .checkedSync ModelVersion.current :=
  AsmExamples.FillI32.sync

example : StrictAsm ⟨add3_i32_src, add3_i32_def, add3_i32_dl⟩ AsmExamples.Add3I32O0.code
    "add3_i32" AsmExamples.add3Contract .checkedAsync ModelVersion.current :=
  AsmExamples.Add3I32O0.async

example : StrictAsm ⟨add3_i32_src, add3_i32_def, add3_i32_dl⟩ AsmExamples.Add3I32.code
    "add3_i32" AsmExamples.add3Contract .checkedAsync ModelVersion.current :=
  AsmExamples.Add3I32.async

/-- The `-O0` and the `-O3` theorems are about different instruction words. -/
theorem add3_O0_O3_code_differ : AsmExamples.Add3I32.code ≠ AsmExamples.Add3I32O0.code := by
  decide +kernel

/-- A certificate type with a model other than the library's has no proof. -/
theorem no_other_model {src : Source} {code : Array (BitVec 32)} {e : String} {c : ContractDesc}
    {p : Profile} :
    ¬ StrictAsm src code e c p { ModelVersion.current with timingTable := "another table" } := by
  intro h
  have := congrArg ModelVersion.timingTable h.model_current
  revert this
  decide +kernel

/-- `fill_i32` with a `read` output buffer. -/
def wrongContract : ContractDesc :=
  { kernel := "fill_i32", args := [⟨.ptr, some .read⟩, ⟨.i32, none⟩] }

theorem fill_accesses : srcAccesses fill_i32_def fill_i32_spec = some [⟨0, .write⟩] := by
  decide +kernel

/-- The contract descriptor is the canonical one of the source: a wrong permission has no
proof, in any profile. -/
theorem fill_wrong_access {code : Array (BitVec 32)} {p : Profile} {m : ModelVersion} :
    ¬ StrictAsm ⟨fill_i32_src, fill_i32_def, fill_i32_dl⟩ code "fill_i32" wrongContract p m := by
  have key : ∀ sp, ¬ Bound ⟨fill_i32_src, fill_i32_def, fill_i32_dl⟩ "fill_i32" wrongContract sp := by
    rintro sp ⟨hs, accs, ha, hc⟩
    rw [AsmExamples.FillI32.src_ok] at hs
    cases hs
    rw [fill_accesses] at ha
    cases ha
    revert hc
    decide +kernel
  rintro ⟨-, h⟩
  cases p <;> obtain ⟨sp, hb, -⟩ := h <;> exact key sp hb

/-- Words that are not of the form `ewText body` (no common prologue) have no proof, in any
profile. -/
theorem no_prologue_no_proof {src : Source} {e : String} {c : ContractDesc} {p : Profile}
    {m : ModelVersion} : ¬ StrictAsm src #[0xBFB00000#32] e c p m := by
  have key : ∀ body : Array (BitVec 32), #[0xBFB00000#32] ≠ ewText body := by
    intro body h
    have h1 := congrArg Array.size h
    have h2 : (ewText body).size = 8 + body.size := by
      simp [ewText, RjLLVM.Fill.prologueCode, RjLLVM.Fill.endCode]
      omega
    simp only [h2, List.size_toArray, List.length_cons, List.length_nil] at h1
    omega
  rintro ⟨-, h⟩
  cases p <;> obtain ⟨sp, -, body, hcode, -⟩ := h <;> exact key body hcode

/-- The entry assumption is satisfiable for the words of `fill_i32`. -/
theorem fill_entry_sat : EntrySat AsmExamples.FillI32.code fill_i32_spec :=
  entrySat_of_bounds (by decide +kernel) (by decide +kernel)

end RjLLVMTest.StrictAsm
