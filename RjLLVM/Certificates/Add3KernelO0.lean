-- SPDX-License-Identifier: MIT
import RjLLVM.Add3KernelO0.KernelISA
import RjLLVM.Add3KernelO0.Hsaco
import RjLLVM.Certificates.Add3Kernel

/-!
# `add3_i32` at `-O0`: the TV3 theorem

`add3_i32_O0_translation_valid` is the kernel certificate (plan §6, §7) for the fixed source
`add3Src` (`fixtures/add3_i32/input.ll`; `fixtures/add3_i32_O0/input.ll` is the same file, byte
for byte) and the fixed code object `add3Hsaco` of `RjLLVM.Add3KernelO0`
(`fixtures/add3_i32_O0/kernel.hsaco`, `llc -O0`; `add3Hsaco_eq`: it is the object `add3Object`
that the launch proofs use), gfx1250, Wave32, one workgroup of 32 work-items.

The statement is that of `RjLLVM.Certificates.Add3Kernel.add3_i32_translation_valid` with the
`-O0` code object and its launch (`add3Inputs`, `add3Launch`, `add3Image`, `add3StateR` of
`RjLLVM.Add3KernelO0`). The contract is the same (`Add3Contract`, `wordsBuf`): the `-O0` object
has the same kernarg layout (32 bytes: `d`, `a`, `b`, `c`), the same code range
(`[0x10000, 0x13000)`) and the same register counts.

The `-O0` hardware computes `b + a + c` (`v_add3_u32 v1, v1, v2, v3` with `v1 = b`, `v2 = a`,
`v3 = c`); the machine side states `a + b + c` and the join uses commutativity.

## The cross-check with `rjdiff`

`rjdiff` (`docs/regression.md`) checks the `-O0` code against the source by differential
execution. `add3_i32_O3_O0_agree` states the cross-check as a theorem: for every input of the
contract and all machine inputs with no external release, the `-O3` machine and the `-O0`
machine reach halts, every finished run of each ends in its halt, and the two halts hold the
same bytes at `[Ad, Ad + 128)` (the `d` buffer). It follows from the two certificates: both
halts hold the source's final `d`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Certificates.Add3KernelO0

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.MemLift (wordOf)
open RjLLVM.Add3KernelO0
open RjLLVM.Add3Kernel (Contract)
open RjLLVM.Certificates.Add3Kernel (wordsBuf Add3Contract contract_sat wordOf_of_nat_fn bufOf_get
  byteAt_wordsBuf srcBase)
open RjLLVM.LLVM.Add3K (SeqRun bufOf outV Bases kernel_source)
open RjLLVM.LLVM.Fill (ofBits valByte valByte_eq_ofBits)
open RjLLVM.Certificates.Fill (srcBytes srcBytes_get)
open RjLLVM.Fill (dwordByte wordOf_of_nat)
open RjIsa.Logic.Cdna5.Lift (noExit mstep)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- The code object of the certificate is the one the launch proofs load. -/
theorem add3Hsaco_eq' : add3Hsaco = add3Object := add3Hsaco_eq

/-! ## Bytes and words -/

theorem image_word {Ad Aa Ab Ac : Nat} {bd : ByteArray} {xa xb xc : Fin 32 → BitVec 32}
    (h : Contract Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)) {l : Nat} (hl : l < 32) :
    let img := add3Image Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)
    wordOf img.byte (Aa + 4 * l) = xa ⟨l, hl⟩ ∧ wordOf img.byte (Ab + 4 * l) = xb ⟨l, hl⟩ ∧
      wordOf img.byte (Ac + 4 * l) = xc ⟨l, hl⟩ := by
  have key : ∀ (xs : Fin 32 → BitVec 32) (A : Nat),
      (∀ i < 128, (add3Image Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)).byte (A + i) =
        BitVec.ofNat 8 (byteAt (wordsBuf xs) i)) →
      wordOf (add3Image Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)).byte (A + 4 * l) =
        xs ⟨l, hl⟩ := by
    intro xs A hA
    have := wordOf_of_nat_fn (M := (add3Image Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)).byte) (a := A + 4 * l) (x := (xs ⟨l, hl⟩).toNat) fun i hi => by
      rw [Nat.add_assoc, hA _ (by omega), byteAt_wordsBuf xs (by omega)]
      congr 3
      · congr 1; apply Fin.ext; show (4 * l + i) / 4 = l; omega
      · omega
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this
  exact ⟨key xa Aa fun i hi => add3Image_byte_a h hi, key xb Ab fun i hi => add3Image_byte_b h hi,
    key xc Ac fun i hi => add3Image_byte_c h hi⟩

/-! ## The theorem -/

/-- **`add3_i32_O0_translation_valid`** (module docstring). -/
theorem add3_i32_O0_translation_valid :
    (∃ Ad Aa Ab Ac bd xa xb xc, Add3Contract Ad Aa Ab Ac bd xa xb xc) ∧
    ∀ (Ad Aa Ab Ac : Nat) (bd : ByteArray) (xa xb xc : Fin 32 → BitVec 32),
      Add3Contract Ad Aa Ab Ac bd xa xb xc →
      let img := add3Image Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)
      (∀ order : List Nat, order.Perm (List.range 32) →
        SeqRun (srcBase Ad) (srcBase Aa) (srcBase Ab) (srcBase Ac) xa xb xc order (srcBytes bd)
          (bufOf (outV xa xb xc))) ∧
      (∀ n < 128, (srcBytes bd)[n]? = some (ofBits (img.byte (Ad + n))) ∧
        (bufOf xa)[n]? = some (ofBits (img.byte (Aa + n))) ∧
        (bufOf xb)[n]? = some (ofBits (img.byte (Ab + n))) ∧
        (bufOf xc)[n]? = some (ofBits (img.byte (Ac + n)))) ∧
      (add3Inputs Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)).codeObject = add3Hsaco ∧
      launch (add3Inputs Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)) =
        .ok (add3Launch Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)) ∧
      ∀ inp : Inputs, (∀ k, inp.releases k = []) →
        ∃ v, Reach (mstep cfg Table.forms5 inp) noExit
              (add3StateR Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)) (.halt v) ∧
          (∀ o, Reach (mstep cfg Table.forms5 inp) noExit
              (add3StateR Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)) o → o.Done →
            o = .halt v) ∧
          (∀ n < 128, (bufOf (outV xa xb xc))[n]? = some (ofBits (v.cu.mem.vm.mem.get (Ad + n)))) ∧
          (∀ x, x < Ad ∨ Ad + 128 ≤ x → v.cu.mem.vm.mem.get x = img.byte x) := by
  refine ⟨contract_sat, fun Ad Aa Ab Ac bd xa xb xc hc => ?_⟩
  intro img
  have h := hc.launch
  have hd := h.d; have ha := h.a; have hb := h.b; have hcc := h.c
  have hn : ∀ {A : Nat}, A + 128 ≤ 2 ^ 64 → (srcBase A).toNat = A := fun hA => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hz : ∀ {A : Nat}, A + 128 ≤ 2 ^ 64 → A ≠ 0 → srcBase A ≠ 0 := fun hA h0 e => by
    apply h0; rw [← hn hA, e]; rfl
  have hB : Bases (srcBase Ad) (srcBase Aa) (srcBase Ab) (srcBase Ac) :=
    { d4 := by rw [hn hd.fits]; exact hd.align, a4 := by rw [hn ha.fits]; exact ha.align,
      b4 := by rw [hn hb.fits]; exact hb.align, c4 := by rw [hn hcc.fits]; exact hcc.align,
      d := by rw [hn hd.fits]; exact hd.fits, a := by rw [hn ha.fits]; exact ha.fits,
      b := by rw [hn hb.fits]; exact hb.fits, c := by rw [hn hcc.fits]; exact hcc.fits,
      d0 := hz hd.fits hc.d0, a0 := hz ha.fits hc.a0, b0 := hz hb.fits hc.b0,
      c0 := hz hcc.fits hc.c0 }
  refine ⟨fun order hperm => kernel_source _ _ _ _ _ _ _ _ (by simp [srcBytes]) hB order hperm,
    fun n hnn => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [srcBytes_get bd hnn, add3Image_byte_d h hnn]
    · rw [bufOf_get xa hnn, add3Image_byte_a h hnn, byteAt_wordsBuf xa hnn]
    · rw [bufOf_get xb hnn, add3Image_byte_b h hnn, byteAt_wordsBuf xb hnn]
    · rw [bufOf_get xc hnn, add3Image_byte_c h hnn, byteAt_wordsBuf xc hnn]
  refine ⟨add3Hsaco_eq.symm, (add3_launch_halt h (inp := {}) fun _ => rfl).1, fun inp hrel => ?_⟩
  obtain ⟨-, v, hr, hu, hbytes, hf⟩ := add3_launch_halt h hrel
  refine ⟨v, hr, hu, fun n hnn => ?_, hf⟩
  have hl : n / 4 < 32 := by omega
  have := hbytes (n / 4) hl (n % 4) (by omega)
  obtain ⟨wa, wb, wc⟩ := image_word h hl
  rw [show Ad + 4 * (n / 4) + n % 4 = Ad + n by omega, wa, wb, wc] at this
  rw [this, bufOf_get _ hnn]
  congr 2
  show BitVec.ofNat 8 ((xb _ + xa _ + xc _).toNat >>> _) = dwordByte (xa _ + xb _ + xc _) _
  rw [BitVec.add_comm (xb _) (xa _)]
  rfl

/-! ## The cross-check of the two configurations -/

/-- A machine byte is fixed by the LLVM byte it stands for. -/
theorem ofBits_inj {x y : BitVec 8} (h : ofBits x = ofBits y) : x = y := by
  unfold ofBits at h
  injection h with h0 h1 h2 h3 h4 h5 h6 h7
  injection h0 with e0; injection h1 with e1; injection h2 with e2; injection h3 with e3
  injection h4 with e4; injection h5 with e5; injection h6 with e6; injection h7 with e7
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **`add3_i32_O3_O0_agree`**: for every input of the contract, the `-O3` and the `-O0` machines
reach halts with the same `d` bytes (module docstring). -/
theorem add3_i32_O3_O0_agree :
    ∀ (Ad Aa Ab Ac : Nat) (bd : ByteArray) (xa xb xc : Fin 32 → BitVec 32),
      Add3Contract Ad Aa Ab Ac bd xa xb xc →
      ∀ inp : Inputs, (∀ k, inp.releases k = []) →
        ∃ v3 v0,
          Reach (mstep cfg Table.forms5 inp) noExit
            (RjLLVM.Add3Kernel.add3StateR Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc))
            (.halt v3) ∧
          (∀ o, Reach (mstep cfg Table.forms5 inp) noExit
              (RjLLVM.Add3Kernel.add3StateR Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb)
                (wordsBuf xc)) o → o.Done → o = .halt v3) ∧
          Reach (mstep cfg Table.forms5 inp) noExit
            (RjLLVM.Add3KernelO0.add3StateR Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb)
              (wordsBuf xc)) (.halt v0) ∧
          (∀ o, Reach (mstep cfg Table.forms5 inp) noExit
              (RjLLVM.Add3KernelO0.add3StateR Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb)
                (wordsBuf xc)) o → o.Done → o = .halt v0) ∧
          ∀ n < 128, v3.cu.mem.vm.mem.get (Ad + n) = v0.cu.mem.vm.mem.get (Ad + n) := by
  intro Ad Aa Ab Ac bd xa xb xc hc inp hrel
  obtain ⟨v3, hr3, hu3, hd3, -⟩ :=
    ((RjLLVM.Certificates.Add3Kernel.add3_i32_translation_valid.2 Ad Aa Ab Ac bd xa xb xc
      hc).2.2.2.2 inp hrel)
  obtain ⟨v0, hr0, hu0, hd0, -⟩ :=
    ((add3_i32_O0_translation_valid.2 Ad Aa Ab Ac bd xa xb xc hc).2.2.2.2 inp hrel)
  refine ⟨v3, v0, hr3, hu3, hr0, hu0, fun n hn => ?_⟩
  have e := (hd3 n hn).symm.trans (hd0 n hn)
  exact ofBits_inj (Option.some.inj e)

end RjLLVM.Certificates.Add3KernelO0
