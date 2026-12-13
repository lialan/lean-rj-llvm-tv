-- SPDX-License-Identifier: MIT
import RjLLVM.Fill.KernelISA
import RjLLVM.LLVM.Fill
import RjLLVM.Fill.Hsaco
import RjLLVM.Tactic

/-!
# `fill_i32`: the TV3 theorem

`fill_i32_translation_valid` is the kernel certificate of plan §6 for the fixed source
`fillSrc` (`fixtures/fill_i32/input.ll`) and the fixed code object `fillHsaco`
(`fixtures/fill_i32/kernel.hsaco`; `fillHsaco_eq` : it is the object `fillObject` that the launch
proofs use), gfx1250, Wave32, one workgroup of 32 work-items.

## The logical contract (`FillContract A buf`)

* `out = A`: 4-byte aligned, not null, `A + 128 ≤ 2^64`;
* the 128-byte output buffer `buf` does not overlap the code (`[0x10000, 0x13000)`) or the
  kernarg segment (`[0x400000, 0x401000)`);
* `value` and the initial content of `buf` are arbitrary;
* the machine gets no external memory release (`inp.releases k = []`): no other agent writes.

`contract_sat` gives one input that meets it.

## The statement

For every input of the contract:

1. **Source** (`kernel_source`): every order of the 32 work-items runs to the end, each
   work-item with exactly one behaviour (defined, no UB, halts), from the output object holding
   `srcBytes buf`, and ends with the object holding `filled value`.
2. **Launch**: `launch` on the code object succeeds.
3. **Target**: the launched machine reaches a halt `v`, and every finished run reaches the same
   halt (`Reach … o → o.Done → o = .halt v`): no fault, no other exit.
4. **Observation**: byte `n < 128` of the output in `v` stands for byte `n` of the source's final
   object (`ofBits`), and every machine byte outside `[A, A + 128)` is the launch image's byte.
5. **Inputs related**: byte `n < 128` of the source's initial object is the image's byte `A + n`.

The source module is elaborated from `fillSrc` by `ll_def_of%`: the LLVM text parser runs at
elaboration time and is trusted (`RjLLVM.LLVM.Text`). Everything else is checked by the kernel. The theorem depends only on Lean's standard
axioms (`allowedAxioms`).
-/

namespace RjLLVM.Certificates.Fill

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjLLVM.Fill
open RjLLVM.LLVM.Fill (SeqRun outMem filled ofBits valByte valByte_eq_ofBits kernel_source)
open RjIsa.Logic.Cdna5.Lift (noExit mstep)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option warn.classDefReducibility false

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- The code object of the certificate is the one the launch proofs load. -/
theorem fillHsaco_eq : fillHsaco = fillObject := by
  apply ByteArray.ext
  kernel_rfl

/-- The logical contract (module docstring). -/
structure FillContract (A : Nat) (buf : ByteArray) : Prop where
  launch : Contract A buf
  nonnull : A ≠ 0

/-- The source's initial output object: the bytes of `buf`, as concrete LLVM bytes. -/
def srcBytes (buf : ByteArray) : Array LeanNanoLlvm.Semantics.MemByte :=
  Array.ofFn (n := 128) fun n => ofBits (BitVec.ofNat 8 (byteAt buf n))

/-- The source's base pointer. -/
abbrev srcBase (A : Nat) : BitVec 64 := BitVec.ofNat 64 A

/-- **`contract_sat`**: the contract has an input. -/
theorem contract_sat : ∃ A buf, FillContract A buf :=
  ⟨0x100000, ⟨Array.replicate 128 0⟩,
    ⟨⟨by decide, rfl, by decide, Or.inr (by decide), Or.inl (by decide)⟩, by decide⟩⟩

theorem filled_get (value : BitVec 32) {n : Nat} (hn : n < 128) :
    (filled value)[n]? = some (ofBits (dwordByte value (n % 4))) := by
  rw [show dwordByte value (n % 4) = value.extractLsb' (8 * (n % 4)) 8 from rfl,
    ← valByte_eq_ofBits value _ (by omega)]
  simp [filled, hn]

theorem srcBytes_get (buf : ByteArray) {n : Nat} (hn : n < 128) :
    (srcBytes buf)[n]? = some (ofBits (BitVec.ofNat 8 (byteAt buf n))) := by
  simp [srcBytes, hn]

/-- **`fill_i32_translation_valid`** (module docstring). -/
theorem fill_i32_translation_valid :
    (∃ A buf, FillContract A buf) ∧
    ∀ (A : Nat) (value : BitVec 32) (buf : ByteArray), FillContract A buf →
      (∀ order : List Nat, order.Perm (List.range 32) →
        SeqRun (srcBase A) value order (outMem (srcBase A) (srcBytes buf))
          (outMem (srcBase A) (filled value))) ∧
      (∀ n < 128, (srcBytes buf)[n]? = some (ofBits ((fillImage A value buf).byte (A + n)))) ∧
      (fillInputs A value buf).codeObject = fillHsaco ∧
      launch (fillInputs A value buf) = .ok (fillLaunch A value buf) ∧
      ∀ inp : Inputs, (∀ k, inp.releases k = []) →
        ∃ v, Reach (mstep cfg Table.forms5 inp) noExit (fillStateR A value buf) (.halt v) ∧
          (∀ o, Reach (mstep cfg Table.forms5 inp) noExit (fillStateR A value buf) o → o.Done →
            o = .halt v) ∧
          (∀ n < 128, (filled value)[n]? = some (ofBits (v.cu.mem.vm.mem.get (A + n)))) ∧
          (∀ x, x < A ∨ A + 128 ≤ x → v.cu.mem.vm.mem.get x = (fillImage A value buf).byte x) := by
  refine ⟨contract_sat, fun A value buf hc => ?_⟩
  have hfits := hc.launch.fits
  have hAn : (srcBase A).toNat = A := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun order hperm => ?_, fun n hn => ?_, ?_⟩
  · refine kernel_source _ value _ (by simp [srcBytes]) ?_ (by rw [hAn]; exact hc.launch.align)
      (by rw [hAn]; exact hfits) order hperm
    intro h0
    apply hc.nonnull
    rw [← hAn, h0]; rfl
  · rw [srcBytes_get buf hn, fillImage_byte_buf hc.launch hn]
  refine ⟨fillHsaco_eq.symm, (fill_launch_halt (value := value) hc.launch (inp := {}) fun _ => rfl).1,
    fun inp hrel => ?_⟩
  obtain ⟨-, v, hr, hu, hb, hf⟩ := fill_launch_halt (value := value) hc.launch hrel
  refine ⟨v, hr, hu, fun n hn => ?_, hf⟩
  have := hb (n / 4) (by omega) (n % 4) (by omega)
  rw [show A + 4 * (n / 4) + n % 4 = A + n by omega] at this
  rw [filled_get value hn, this]
