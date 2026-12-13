-- SPDX-License-Identifier: MIT
import RjLLVM.Fill.Inputs
import RjIsa.Logic.Cdna5.Lift.LaunchImage
import RjLLVM.Tactic

/-!
# `fill_i32`: the parse of the code object, as a constant

The parse of `fillObject` (ELF, program headers, sections, `.kd` symbols, the msgpack metadata
note) does not depend on the kernarg bytes or the buffer. One kernel evaluation
(`parse_tuple`, `kernel_rfl`) checks all that the launch reads from it:

* `parseExecutable fillObject` succeeds; its first gfx1250 code object is `fillCo`;
* the `fill_i32.kd` symbol is at offset `0x4C0` (the descriptor is at `0x104C0`);
* `loadToMemory fillCo 0x10000` is `fillCodeSegs`: the three PT_LOADs, given here as literals
  (bases, file bytes as slices of `fillObject`, memory sizes, permissions, the code flag);
* the metadata entry of `fill_i32` asks for a 12-byte kernarg segment, aligned to 16
  (`kernargAlign`: `.kernarg_segment_align` 8, at least 16).

The kernel evaluates the parse once, in `parse_tuple`. Every later fact uses the literals. That
one check is slow: about 2 minutes and 40 GB of memory with Lean v4.36.0. The kernel reads a
`ByteArray` byte by walking the list of its bytes, and the section headers are at the end of the
3,304-byte file.
-/

namespace RjLLVM.Fill

open RjIsa RjIsa.Launch RjIsa.Logic.Cdna5.Lift

set_option maxRecDepth 100000

/-! ## The literals -/

def codeSeg0 : Segment :=
  { name := "PT_LOAD[0]", base := 0x10000, bytes := slice fillObject 0 0x500, size := 0x500,
    perm := { executable := true }, code := false }

def codeSeg1 : Segment :=
  { name := "PT_LOAD[1]", base := 0x11500, bytes := slice fillObject 0x500 0x200, size := 0x200,
    perm := { executable := true }, code := true }

def codeSeg2 : Segment :=
  { name := "PT_LOAD[2]", base := 0x12700, bytes := slice fillObject 0x700 0x70, size := 0x900,
    perm := { executable := true }, code := false }

/-- What `loadToMemory` writes for `fillObject` at `0x10000`: PT_LOAD 0 (R, file `[0, 0x500)`
at `0x10000`), PT_LOAD 1 (R X, the text, file `[0x500, 0x700)` at `0x11500`), PT_LOAD 2 (R W,
file `[0x700, 0x770)` at `0x12700`, 0x900 bytes mapped). -/
def fillCodeSegs : Array Segment := #[codeSeg0, codeSeg1, codeSeg2]

/-- The `.kd` offset of `fill_i32`. -/
def kdOff : Nat := 0x4C0

/-- The parsed executable. -/
def fillCos : Array CodeObject := getOk (parseExecutable fillObject) #[]

/-- An empty code object (no `.kd` symbol). -/
def emptyCo : CodeObject :=
  { image := .empty, ehdr := Ehdr.read .empty, phdrs := #[], sections := #[], kdSymbols := #[],
    relas := #[], target := none }

/-- The gfx1250 code object. -/
def fillCo : CodeObject := (codeObjectsFor fillCos .gfx1250)[0]?.getD emptyCo

/-- The one kernel evaluation of the parse: the `.kd` offset, the PT_LOAD segments, the
kernarg alignment and size of the metadata entry. -/
theorem parse_tuple :
    ((parseExecutable fillObject).isOk, ((codeObjectsFor fillCos .gfx1250)[0]?).isSome,
      fillCo.kdOffset "fill_i32", loadToMemory fillCo codeBase,
      kernargAlign (entryOf fillCo "fill_i32"),
      (entryOf fillCo "fill_i32").bind (·.intField? ".kernarg_segment_size")) =
    (true, true, kdOff, some fillCodeSegs, 16, some 12) := by
  kernel_rfl

theorem parse_facts :
    parseExecutable fillObject = .ok fillCos ∧
    (codeObjectsFor fillCos .gfx1250)[0]? = some fillCo ∧
    fillCo.kdOffset "fill_i32" = kdOff ∧
    loadToMemory fillCo codeBase = some fillCodeSegs ∧
    kernargAlign (entryOf fillCo "fill_i32") = 16 ∧
    (entryOf fillCo "fill_i32").bind (·.intField? ".kernarg_segment_size") = some 12 := by
  have ht := parse_tuple
  simp only [Prod.mk.injEq] at ht
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ht
  exact ⟨eq_ok_getOk #[] h0, eq_some_getD emptyCo h1, h2, h3, h4, h5⟩

theorem fillObject_size : fillObject.size = 3304 := by decide +kernel

end RjLLVM.Fill
