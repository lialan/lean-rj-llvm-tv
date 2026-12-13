-- SPDX-License-Identifier: MIT
import RjLLVM.Add3Kernel.KernelISA
import RjLLVM.Add3Kernel.Hsaco
import RjLLVM.LLVM.Add3Seq
import RjLLVM.Certificates.Fill

/-!
# `add3_i32`: the TV3 theorem

`add3_i32_translation_valid` is the kernel certificate (plan §6, §7) for the fixed source
`add3Src` (`fixtures/add3_i32/input.ll`) and the fixed code object `add3Hsaco`
(`fixtures/add3_i32/kernel.hsaco`, `llc -O3`; `add3Hsaco_eq`: it is the object `add3Object` that
the launch proofs use), gfx1250, Wave32, one workgroup of 32 work-items.

## The logical contract (`Add3Contract Ad Aa Ab Ac bd xa xb xc`)

* `d = Ad`, `a = Aa`, `b = Ab`, `c = Ac`: each 4-byte aligned, not null, `A + 128 ≤ 2^64`;
* the four 128-byte buffers are pairwise disjoint and do not overlap the code
  (`[0x10000, 0x13000)`) or the kernarg segment (`[0x400000, 0x401000)`);
* the initial content `bd` of `d` is arbitrary (128 bytes);
* `a`, `b`, `c` hold arbitrary words `xa`, `xb`, `xc` (`wordsBuf`: 32 little-endian words each,
  so every 128-byte content is covered), different in every lane;
* the machine gets no external memory release: no other agent writes.

`contract_sat` gives one input that meets it.

## The statement

For every input of the contract:

1. **Source** (`kernel_source`): every order of the 32 work-items runs to the end, each
   work-item with exactly one behaviour (defined, halts), and `d` ends as
   `bufOf (outV xa xb xc)`: word `i` is `xb i + xa i + xc i` (mod `2^32`).
2. **Inputs related**: byte `n < 128` of each source buffer stands for byte `n` of the machine
   buffer in the launch image (`ofBits`).
3. **Launch**: the code object is `add3Hsaco`, and `launch` succeeds.
4. **Target**: the launched machine reaches a halt `v`, and every finished run reaches it.
5. **Observation**: byte `n < 128` of `d` in `v` stands for byte `n` of the source's final `d`,
   and every machine byte outside `[Ad, Ad + 128)` is the launch image's byte.

The hardware computes `b + a + c` (`v_add3_u32 v1, v2, v1, v3`), the source `(b + a) + c`; the
machine side states `a + b + c` and the join uses commutativity.

The source module is elaborated from `add3Src` by `ll_def_of%`: the LLVM text parser runs at
elaboration time and is trusted (`RjLLVM.LLVM.Text`). Everything else is checked by the kernel.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Certificates.Add3Kernel

open RjIsa RjIsa.Launch RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
open RjIsa.Logic.Cdna5.MemLift (wordOf)
open RjLLVM.Add3Kernel
open RjLLVM.LLVM.Add3K (SeqRun bufOf outV Bases kernel_source)
open RjLLVM.LLVM.Fill (ofBits valByte valByte_eq_ofBits)
open RjLLVM.Certificates.Fill (srcBytes srcBytes_get)
open RjLLVM.Fill (dwordByte wordOf_of_nat)
open RjIsa.Logic.Cdna5.Lift (noExit mstep)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option warn.classDefReducibility false

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- The code object of the certificate is the one the launch proofs load. -/
theorem add3Hsaco_eq' : add3Hsaco = add3Object := add3Hsaco_eq

/-! ## Input buffers from words -/

/-- 32 words as 128 little-endian bytes. -/
def wordsBuf (xs : Fin 32 → BitVec 32) : ByteArray :=
  ⟨Array.ofFn (n := 128) fun n => ((xs ⟨n.val / 4, by omega⟩).toNat >>> (8 * (n.val % 4))).toUInt8⟩

theorem wordsBuf_size (xs : Fin 32 → BitVec 32) : (wordsBuf xs).size = 128 := by
  simp [wordsBuf, ByteArray.size]

theorem byteAt_ofFn (f : Fin 128 → Nat) {n : Nat} (hn : n < 128) :
    byteAt ⟨Array.ofFn (n := 128) fun k => (f k).toUInt8⟩ n = f ⟨n, hn⟩ % 256 := by
  unfold byteAt
  rw [show (ByteArray.mk (Array.ofFn (n := 128) fun k => (f k).toUInt8))[n]? =
    (Array.ofFn (n := 128) fun k => (f k).toUInt8)[n]? from rfl]
  simp [hn]

theorem byteAt_wordsBuf (xs : Fin 32 → BitVec 32) {n : Nat} (hn : n < 128) :
    BitVec.ofNat 8 (byteAt (wordsBuf xs) n) =
      BitVec.ofNat 8 ((xs ⟨n / 4, by omega⟩).toNat >>> (8 * (n % 4))) := by
  unfold wordsBuf
  rw [byteAt_ofFn (fun k => (xs ⟨k.val / 4, by omega⟩).toNat >>> (8 * (k.val % 4))) hn,
    ofNat8_mod]

/-- The logical contract (module docstring). -/
structure Add3Contract (Ad Aa Ab Ac : Nat) (bd : ByteArray) (xa xb xc : Fin 32 → BitVec 32) :
    Prop where
  launch : Contract Ad Aa Ab Ac bd (wordsBuf xa) (wordsBuf xb) (wordsBuf xc)
  d0 : Ad ≠ 0
  a0 : Aa ≠ 0
  b0 : Ab ≠ 0
  c0 : Ac ≠ 0

/-- **`contract_sat`**: the contract has an input. -/
theorem contract_sat : ∃ Ad Aa Ab Ac bd xa xb xc, Add3Contract Ad Aa Ab Ac bd xa xb xc := by
  refine ⟨0x100000, 0x100100, 0x100200, 0x100300, ⟨Array.replicate 128 0⟩, fun _ => 0,
    fun _ => 0, fun _ => 0, ⟨?_, by decide, by decide, by decide, by decide⟩⟩
  have hb : ∀ A, A % 4 = 0 → A + 128 ≤ 0x400000 → 0x13000 ≤ A →
      ∀ xs : Fin 32 → BitVec 32, BufOk A (wordsBuf xs) := fun A h1 h2 h3 xs =>
    ⟨h1, wordsBuf_size xs, by omega, Or.inr (by unfold codeEnd; omega),
      Or.inl (by unfold kernargAddr; omega)⟩
  exact ⟨⟨by decide, rfl, by decide, Or.inr (by decide), Or.inl (by decide)⟩,
    hb _ (by decide) (by decide) (by decide) _, hb _ (by decide) (by decide) (by decide) _,
    hb _ (by decide) (by decide) (by decide) _, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-! ## Bytes and words -/

/-- `Fill.wordOf_of_nat` for a byte function. -/
theorem wordOf_of_nat_fn {M : Nat → BitVec 8} {a x : Nat}
    (h : ∀ i < 4, M (a + i) = BitVec.ofNat 8 (x >>> (8 * i))) :
    wordOf M a = BitVec.ofNat 32 x := by
  have hget : ({ init := M } : Backing).get = M := by
    funext y; simp [Backing.get]
  have := wordOf_of_nat (m := { init := M }) (a := a) (x := x) (by rw [hget]; exact h)
  rwa [hget] at this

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

theorem bufOf_get (xs : Fin 32 → BitVec 32) {n : Nat} (hn : n < 128) :
    (bufOf xs)[n]? = some (ofBits (BitVec.ofNat 8 ((xs ⟨n / 4, by omega⟩).toNat >>> (8 * (n % 4))))) := by
  rw [show BitVec.ofNat 8 ((xs ⟨n / 4, by omega⟩).toNat >>> (8 * (n % 4))) =
      (xs ⟨n / 4, by omega⟩).extractLsb' (8 * (n % 4)) 8 from rfl,
    ← valByte_eq_ofBits _ _ (by omega)]
  simp [bufOf, hn]

/-! ## The theorem -/

/-- The source's base pointers. -/
abbrev srcBase (A : Nat) : BitVec 64 := BitVec.ofNat 64 A

/-- **`add3_i32_translation_valid`** (module docstring). -/
theorem add3_i32_translation_valid :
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

end RjLLVM.Certificates.Add3Kernel
