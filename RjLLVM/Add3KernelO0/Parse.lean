-- SPDX-License-Identifier: MIT
import RjLLVM.Add3KernelO0.Inputs
import RjIsa.Logic.Cdna5.Lift.LaunchImage
import RjLLVM.Tactic

/-!
# `add3_i32` at `-O0`: the parse of the code object, as a constant

The parse of `add3Object` (ELF, program headers, sections, `.kd` symbols, the msgpack metadata
note) does not depend on the kernarg bytes or the buffers. One kernel evaluation
(`parse_tuple`, `kernel_rfl`) checks all that the launch reads from it:

* `parseExecutable add3Object` succeeds; its first gfx1250 code object is `add3Co`;
* the `add3_i32.kd` symbol is at offset `0x5C0` (the descriptor is at `0x105C0`);
* `loadToMemory add3Co 0x10000` is `add3CodeSegs`: the three PT_LOADs, given here as literals
  (bases, file bytes as slices of `add3Object`, memory sizes, permissions, the code flag);
* the metadata entry of `add3_i32` asks for a 32-byte kernarg segment, aligned to 16
  (`kernargAlign`: `.kernarg_segment_align` 8, at least 16).

`add3Object` is the `-O0` code object (`fixtures/add3_i32_O0/kernel.hsaco`, 3,688 bytes). Its
text segment is longer than the `-O3` one (`0x280` bytes), so PT_LOAD 2 starts at file offset
`0x880` (`0x12880` in memory) and maps `0x780` bytes: the mapped range still ends at `0x13000`.

The kernel evaluates the parse once, in `parse_tuple`. Every later fact uses the literals. That
one check is slow (see `RjLLVM.Fill.Parse`): the kernel reads a `ByteArray` byte by walking the
list of its bytes, and the section headers are at the end of the 3,688-byte file.
-/

namespace RjLLVM.Add3KernelO0

open RjIsa RjIsa.Launch RjIsa.Logic.Cdna5.Lift
open RjLLVM.Add3Kernel (codeBase)

set_option maxRecDepth 100000

/-! ## The literals -/

def codeSeg0 : Segment :=
  { name := "PT_LOAD[0]", base := 0x10000, bytes := slice add3Object 0 0x600, size := 0x600,
    perm := { executable := true }, code := false }

def codeSeg1 : Segment :=
  { name := "PT_LOAD[1]", base := 0x11600, bytes := slice add3Object 0x600 0x280, size := 0x280,
    perm := { executable := true }, code := true }

def codeSeg2 : Segment :=
  { name := "PT_LOAD[2]", base := 0x12880, bytes := slice add3Object 0x880 0x70, size := 0x780,
    perm := { executable := true }, code := false }

/-- What `loadToMemory` writes for `add3Object` at `0x10000`: PT_LOAD 0 (R, file `[0, 0x600)`
at `0x10000`), PT_LOAD 1 (R X, the text, file `[0x600, 0x880)` at `0x11600`), PT_LOAD 2 (R W,
file `[0x880, 0x8F0)` at `0x12880`, 0x780 bytes mapped). -/
def add3CodeSegs : Array Segment := #[codeSeg0, codeSeg1, codeSeg2]

/-- The `.kd` offset of `add3_i32`. -/
def kdOff : Nat := 0x5C0

/-- The parsed executable. -/
def add3Cos : Array CodeObject := getOk (parseExecutable add3Object) #[]

/-- An empty code object (no `.kd` symbol). -/
def emptyCo : CodeObject :=
  { image := .empty, ehdr := Ehdr.read .empty, phdrs := #[], sections := #[], kdSymbols := #[],
    relas := #[], target := none }

/-- The gfx1250 code object. -/
def add3Co : CodeObject := (codeObjectsFor add3Cos .gfx1250)[0]?.getD emptyCo

-- The default heartbeat limit is too small for this kernel check.
set_option maxHeartbeats 2000000 in
/-- The one kernel evaluation of the parse: the `.kd` offset, the PT_LOAD segments, the
kernarg alignment and size of the metadata entry. -/
theorem parse_tuple :
    ((parseExecutable add3Object).isOk, ((codeObjectsFor add3Cos .gfx1250)[0]?).isSome,
      add3Co.kdOffset "add3_i32", loadToMemory add3Co codeBase,
      kernargAlign (entryOf add3Co "add3_i32"),
      (entryOf add3Co "add3_i32").bind (·.intField? ".kernarg_segment_size")) =
    (true, true, kdOff, some add3CodeSegs, 16, some 32) := by
  kernel_rfl

theorem parse_facts :
    parseExecutable add3Object = .ok add3Cos ∧
    (codeObjectsFor add3Cos .gfx1250)[0]? = some add3Co ∧
    add3Co.kdOffset "add3_i32" = kdOff ∧
    loadToMemory add3Co codeBase = some add3CodeSegs ∧
    kernargAlign (entryOf add3Co "add3_i32") = 16 ∧
    (entryOf add3Co "add3_i32").bind (·.intField? ".kernarg_segment_size") = some 32 := by
  have ht := parse_tuple
  simp only [Prod.mk.injEq] at ht
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ht
  exact ⟨eq_ok_getOk #[] h0, eq_some_getD emptyCo h1, h2, h3, h4, h5⟩

end RjLLVM.Add3KernelO0
