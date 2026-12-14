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
* The claim version is 3 (`claim_version`); a certificate type of claim version 2 (the assembly
  path with the hypothesis `fidelity`) has no proof (`no_old_claim`).
* The module check of the registry source (`fill_module`), and the end-to-end corollaries
  against the module's own tables and layout (`fill_sync_module`, `add3_async_module`).
-/

set_option maxRecDepth 100000

namespace RjLLVMTest.StrictAsm

open RjLLVM.Gen RjLLVM.Gen.Source RjLLVM.Gen.Source.Examples RjLLVM.Strict

example : StrictAsm ⟨fill_i32_src, fill_i32_def, fill_i32_dl, AsmExamples.fill_i32_top⟩
    AsmExamples.FillI32.code "fill_i32" AsmExamples.FillI32.contract
    .checkedSync ModelVersion.current :=
  AsmExamples.FillI32.sync

example : StrictAsm ⟨add3_i32_src, add3_i32_def, add3_i32_dl, AsmExamples.add3_i32_top⟩
    AsmExamples.Add3I32O0.code "add3_i32" AsmExamples.add3Contract
    .checkedAsync ModelVersion.current :=
  AsmExamples.Add3I32O0.async

example : StrictAsm ⟨add3_i32_src, add3_i32_def, add3_i32_dl, AsmExamples.add3_i32_top⟩
    AsmExamples.Add3I32.code "add3_i32" AsmExamples.add3Contract
    .checkedAsync ModelVersion.current :=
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
    ¬ StrictAsm ⟨fill_i32_src, fill_i32_def, fill_i32_dl, AsmExamples.fill_i32_top⟩ code
      "fill_i32" wrongContract p m := by
  have key : ∀ sp,
      ¬ Bound ⟨fill_i32_src, fill_i32_def, fill_i32_dl, AsmExamples.fill_i32_top⟩ "fill_i32"
        wrongContract sp := by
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
  cases p with
  | legacySync => obtain ⟨sp, -, body, hcode, -⟩ := h; exact key body hcode
  | checkedSync => obtain ⟨sp, -, -, body, hcode, -⟩ := h; exact key body hcode
  | checkedAsync => obtain ⟨sp, -, -, body, hcode, -⟩ := h; exact key body hcode

/-- The claim version of this checkout (`RjLLVM.Strict.claimVersion`): 3, the assembly path
with `ModuleEnv` and the full module `ewFullAt`. -/
theorem claim_version : ModelVersion.current.claim = 3 := rfl

/-- A certificate type of claim version 2 has no proof. -/
theorem no_old_claim {src : Source} {code : Array (BitVec 32)} {e : String} {c : ContractDesc}
    {p : Profile} : ¬ StrictAsm src code e c p { ModelVersion.current with claim := 2 } := by
  intro h
  have := congrArg ModelVersion.claim h.model_current
  revert this
  decide +kernel

/-- The module check of `fill_i32`: `initModuleExec` of the parsed module gives tables that pass
`envOk`, no inaccessible object, and the definition of `@fill_i32` is `fill_i32_def`. -/
theorem fill_module :
    ModuleEnv ⟨fill_i32_src, fill_i32_def, fill_i32_dl, AsmExamples.fill_i32_top⟩ "fill_i32" :=
  ModuleEnv.of_checks (by decide +kernel) (by kernel_rfl)

/-- The `checked-sync` registry theorem of `fill_i32`, against the full module of its source
with the module's own tables and layout. -/
theorem fill_sync_module :
    ∃ sp mem fns decls,
      ∃ ht : ModuleTables ⟨fill_i32_src, fill_i32_def, fill_i32_dl, AsmExamples.fill_i32_top⟩
        "fill_i32" mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, ∃ body,
        AsmExamples.FillI32.code = ewText body ∧ EntrySat AsmExamples.FillI32.code sp ∧
        ∀ eb init, EntryOn AsmExamples.FillI32.code sp eb init →
          AsmSync fill_i32_def fill_i32_dl sp body eb init
            (RjLLVM.Refinement.TV3.ewFullAt fns decls fill_i32_def fill_i32_dl sp init
              (RjLLVM.Refinement.TV3.moduleLayout mem ht.wf ht.inacc hout)) :=
  StrictAsm.checkedSync_module AsmExamples.FillI32.sync

/-- The `checked-async` registry theorem of `add3_i32` (`-O3`), against the full module of its
source with the module's own tables and layout. -/
theorem add3_async_module :
    ∃ sp mem fns decls,
      ∃ ht : ModuleTables ⟨add3_i32_src, add3_i32_def, add3_i32_dl, AsmExamples.add3_i32_top⟩
        "add3_i32" mem fns decls,
      ∃ hout : isPtrAt sp.params sp.out = true, ∃ body,
        AsmExamples.Add3I32.code = ewText body ∧ EntrySat AsmExamples.Add3I32.code sp ∧
        ∀ eb init, EntryOn AsmExamples.Add3I32.code sp eb init → ∃ P k0,
          RjLLVM.Refinement.Async.EWCheckedAsyncAt add3_i32_def add3_i32_dl sp body eb init
            (RjLLVM.Refinement.TV3.ewFullAt fns decls add3_i32_def add3_i32_dl sp init
              (RjLLVM.Refinement.TV3.moduleLayout mem ht.wf ht.inacc hout)) P k0 :=
  StrictAsm.checkedAsync_module AsmExamples.Add3I32.async

/-- The entry assumption is satisfiable for the words of `fill_i32`. -/
theorem fill_entry_sat : EntrySat AsmExamples.FillI32.code fill_i32_spec :=
  entrySat_of_bounds (by decide +kernel) (by decide +kernel)

end RjLLVMTest.StrictAsm
