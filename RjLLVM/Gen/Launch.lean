-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Launch.Kernarg
import RjLLVM.Gen.Launch.Image
import RjLLVM.Gen.Launch.Dispatch
import RjLLVM.Gen.Launch.Segs
import RjLLVM.Fill.Code
import RjIsa.Logic.Cdna5.MachineLift

/-!
# Elementwise kernels: the launch theorem, once for every kernel

`ew_launch` is the launch theorem of every elementwise kernel (`RjLLVM.Gen.EWSpec`): for a code
object `B`, a kernel `name` with parameter list `ps` and the code words `body`, it needs only

* `ObjFacts B name ps body`: what the code object gives (the parse, the descriptor, the entry,
  the code segments, the text `prologueCode ++ body ++ endCode` at the entry, the kernarg layout
  of the metadata). Each field is a closed fact about constants; a generated module proves each
  one by evaluation (`scripts/gen_ew_launch.py`);
* `EWLaunchContract ps bases`: the pointers are 4-byte aligned, not null, below `2^64 - 128`,
  pairwise 128 bytes apart, and off the code window `[ewCodeBase, ewCodeEnd)` and the kernarg page.

## The launch

`ewInputs B name ps bases bufs args`: the code object `B` at `0x10000`, one workgroup of 32
work-items (grid and workgroup `(32,1,1)`, one dimension), the kernarg segment at `0x400000` as
raw bytes `kargBytesOf ps bases args` (`KernargSpec.raw`), and for each pointer parameter `k`, in
parameter order, the buffer `wordsBuf (bufs k)` (128 bytes) at `bases k`, on `DeviceConfig.mi455x`.

## The image

The image is the code segments, the kernarg segment, then the buffers. Under the contract and
`ObjFacts`, no two of them cover the same byte: the code segments lie in the code window, the
kernarg segment (at most 4096 bytes) on the kernarg page `[0x400000, 0x401000)`, and each buffer
off both. A byte of the kernarg page past `kargSize ps` is 0.

## The code window

`ewCodeEnd = 0x20000`: every code segment, the descriptor and the code pages must lie in
`[0x10000, 0x20000)` (64 KiB). The fixtures use `[0x10000, 0x13000)`. A larger code object fails
the check `ObjFacts.specsOk`, not the theorem.
-/

namespace RjLLVM.Gen

open RjIsa RjIsa.Launch RjIsa.Mem RjIsa.Machine RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.Fill (ReadyOn)

set_option maxRecDepth 100000

/-! ## The launch inputs and the contract -/

/-- The launch of an elementwise kernel (module docstring). -/
def ewInputs (B : ByteArray) (name : String) (ps : List Param) (bases : Nat → Nat)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) : LaunchInputs :=
  { codeObject := B, kernel := name, grid := ⟨32, 1, 1⟩, workgroup := ⟨32, 1, 1⟩, dims := 1,
    codeBase := ewCodeBase, kernargAddress := ewKargAddr, kernarg := .raw (kargBytesOf ps bases args),
    buffers := ptrBufs ps bases bufs, device := DeviceConfig.mi455x }

/-- What the launch theorem assumes about the pointers (module docstring). -/
structure EWLaunchContract (ps : List Param) (bases : Nat → Nat) : Prop where
  align : ∀ k, isPtrAt ps k = true → bases k % 4 = 0
  nonnull : ∀ k, isPtrAt ps k = true → bases k ≠ 0
  fits : ∀ k, isPtrAt ps k = true → bases k + 128 ≤ 2 ^ 64
  code : ∀ k, isPtrAt ps k = true → bases k + 128 ≤ ewCodeBase ∨ ewCodeEnd ≤ bases k
  kernarg : ∀ k, isPtrAt ps k = true → bases k + 128 ≤ ewKargAddr ∨ ewKargAddr + 4096 ≤ bases k
  sep : ∀ j k, isPtrAt ps j = true → isPtrAt ps k = true → j ≠ k →
    bases j + 128 ≤ bases k ∨ bases k + 128 ≤ bases j

/-! ## The per-kernel facts -/

/-- The text of an elementwise kernel: the common prologue, the body, `s_endpgm`. -/
def ewText (body : Array (BitVec 32)) : Array (BitVec 32) :=
  RjLLVM.Fill.prologueCode ++ body ++ RjLLVM.Fill.endCode

/-- Metadata argument `a` is parameter `p` at kernarg offset `off`. -/
def mdArgOk (a : MdValue) (p : Param) (off : Nat) : Bool :=
  a.intField? ".offset" == some off && a.intField? ".size" == some p.size &&
    match p with
    | .ptr => a.textFieldIs ".value_kind" "global_buffer"
    | .i32 => a.textFieldIs ".value_kind" "by_value"

/-- The `.args` of the metadata entry are the parameters `ps`, at their offsets, and nothing
else (no hidden argument). -/
def mdArgsOk (entry : Option MdValue) (ps : List Param) : Bool :=
  match entry.bind (·.field? ".args") with
  | some (.arr xs) =>
    xs.size == ps.length &&
      (xs.toList.zip (ps.zip (kargOffsets ps))).all fun (a, p, off) => mdArgOk a p off
  | _ => false

/-- The words of `code` are at `b` in the file through the ranges `specs`. -/
def textWordsOk (B : ByteArray) (specs : List SegSpec) (b : Nat) (code : Array (BitVec 32)) : Bool :=
  (List.range code.size).all fun k =>
    BitVec.ofNat 32 (leValue ((Array.range 4).map fun i =>
      BitVec.ofNat 8 (fileByte B specs (b + 4 * k + i)))) == code[k]!

/-- The 64 descriptor bytes at `a`, from the file through the ranges `specs`. -/
def kdBytesOf (B : ByteArray) (specs : List SegSpec) (a : Nat) : ByteArray :=
  ⟨(Array.range 64).map fun i => (fileByte B specs (a + i)).toUInt8⟩

/-- The instruction-cache lines of `n` words at `b` (with the fetch window's margin) are on code
pages of the image of `segs` and below `2^64`. -/
def linesOk (segs : Array Segment) (b n : Nat) : Bool :=
  let lo := RjIsa.Logic.MachineLift.lineOf b
  let hi := RjIsa.Logic.MachineLift.lineOf (b + 4 * n + 11) + 64
  decide (hi ≤ 2 ^ 64) &&
    (List.range (hi - lo)).all fun j =>
      ({ segments := segs } : LaunchImage).codePages.contains ((lo + j) - (lo + j) % 4096)

/-- What the code object `B` gives for kernel `name` with parameters `ps` and body `body`. The
data fields are literals; the first seven facts come from three evaluations of the parse
(`ObjFacts.ofCheck`: the ELF part, the metadata note, the metadata entry), the others from
evaluations on the literals. -/
structure ObjFacts (B : ByteArray) (name : String) (ps : List Param) (body : Array (BitVec 32)) where
  cos : Array CodeObject
  co : CodeObject
  /-- The PT_LOADs; `segsOf B specs` are the code segments (`loadToMemory`). -/
  specs : List SegSpec
  /-- The offset of the `.kd` symbol. -/
  kdOff : Nat
  /-- The ELF virtual address of the entry. -/
  entryVaddr : Nat
  /-- The descriptor's entry offset. -/
  eoff : BitVec 64
  /-- The descriptor's `COMPUTE_PGM_RSRC3`. -/
  rsrc3 : Nat
  parse : parseExecutable B = .ok cos
  target : (codeObjectsFor cos .gfx1250)[0]? = some co
  symbol : co.kdOffset name = kdOff
  load : loadToMemory co ewCodeBase = some (segsOf B specs)
  kargAlign : ewKargAddr % kernargAlign (entryOf co name) = 0
  kargSizeMd : (entryOf co name).bind (·.intField? ".kernarg_segment_size") = some (kargSize ps)
  args : mdArgsOk (entryOf co name) ps = true
  kdOff_pos : 0 < kdOff
  kdIn : ewCodeBase + kdOff + 64 ≤ ewCodeEnd
  kd : KernelDescriptor.decode (kdBytesOf B specs (ewCodeBase + kdOff)) = ewKd (kargSize ps) eoff rsrc3
  entry : BitVec.ofNat 64 (ewCodeBase + kdOff) + eoff = BitVec.ofNat 64 (ewCodeBase + entryVaddr)
  textIn : ewCodeBase + entryVaddr + 4 * (ewText body).size ≤ ewCodeEnd
  words : textWordsOk B specs (ewCodeBase + entryVaddr) (ewText body) = true
  lines : linesOk (segsOf B specs) (ewCodeBase + entryVaddr) (ewText body).size = true
  specsOk : specsOk B specs = true
  pagesIn : ({ segments := segsOf B specs } : LaunchImage).codePages.all
    (fun p => ewCodeBase ≤ p && p + 4096 ≤ ewCodeEnd) = true
  ksz_pos : 0 < kargSize ps
  ksz_le : kargSize ps ≤ 4096

/-! ## The per-kernel check -/

/-- An empty code object (no `.kd` symbol). -/
def emptyCo : CodeObject :=
  { image := .empty, ehdr := Ehdr.read .empty, phdrs := #[], sections := #[], kdSymbols := #[],
    relas := #[], target := none }

/-- The parsed executable. -/
def cosOf (B : ByteArray) : Array CodeObject := getOk (parseExecutable B) #[]

/-- Its first gfx1250 code object. -/
def coOf (B : ByteArray) : CodeObject := (codeObjectsFor (cosOf B) .gfx1250)[0]?.getD emptyCo

/-- `n` bytes of `B` from `o`, as a list. `slice` copies them one push at a time, which the kernel
evaluates slowly; the note check compares the two once, by evaluation. -/
def fastSlice (B : ByteArray) (o n : Nat) : ByteArray := ⟨⟨(B.data.toList.drop o).take n⟩⟩

/-- The ELF part of the parse (one kernel evaluation): the parse succeeds, it has a gfx1250 code
object, the `.kd` offset of `name`, the code segments, and the code object's image. -/
def elfCheck (B : ByteArray) (name : String) :
    Bool × Bool × Nat × Option (Array Segment) × ByteArray :=
  ((parseExecutable B).isOk, ((codeObjectsFor (cosOf B) .gfx1250)[0]?).isSome,
    (coOf B).kdOffset name, loadToMemory (coOf B) ewCodeBase, (coOf B).image)

/-- `parseMetadata` after `findMetadataNote`: the note payload `P` decodes to one map. -/
def parsePayload (P : ByteArray) : Except MetadataError MdValue :=
  match readValue P 40 0 {} with
  | some (v@(.map _), c) => if c.off == P.size then .ok v else .error .encoding
  | _ => .error .encoding

theorem parseMetadata_of_note {B P : ByteArray} (h : findMetadataNote B = some P) :
    parseMetadata B = parsePayload P := by
  unfold parseMetadata
  rw [h]
  rfl

/-- The metadata entry of `kernel` in the note payload `P`. -/
def payloadEntry (P : ByteArray) (kernel : String) : Option MdValue :=
  match parsePayload P with
  | .ok root => kernelMetadata? root kernel
  | .error _ => none

/-- The metadata part of the parse (one kernel evaluation, on the note payload `P`): the kernarg
alignment, the kernarg size and the arguments of the entry of `name`. -/
def mdCheck (P : ByteArray) (name : String) (ps : List Param) : Bool × Option Nat × Bool :=
  (ewKargAddr % kernargAlign (payloadEntry P name) == 0,
    (payloadEntry P name).bind (·.intField? ".kernarg_segment_size"),
    mdArgsOk (payloadEntry P name) ps)

theorem entryOf_of_note {co : CodeObject} {B P : ByteArray} (himg : co.image = B)
    (h : findMetadataNote B = some P) (name : String) : entryOf co name = payloadEntry P name := by
  unfold entryOf payloadEntry
  rw [himg, parseMetadata_of_note h]
  rfl

theorem elfCheck_facts {B : ByteArray} {name : String} {kdOff : Nat} {segs : Array Segment}
    (h : elfCheck B name = (true, true, kdOff, some segs, B)) :
    (parseExecutable B).isOk = true ∧ ((codeObjectsFor (cosOf B) .gfx1250)[0]?).isSome = true ∧
      (coOf B).kdOffset name = kdOff ∧ loadToMemory (coOf B) ewCodeBase = some segs ∧
      (coOf B).image = B := by
  simpa only [elfCheck, Prod.mk.injEq] using h

theorem mdCheck_facts {P : ByteArray} {name : String} {ps : List Param} {n : Nat}
    (h : mdCheck P name ps = (true, some n, true)) :
    ewKargAddr % kernargAlign (payloadEntry P name) = 0 ∧
      (payloadEntry P name).bind (·.intField? ".kernarg_segment_size") = some n ∧
      mdArgsOk (payloadEntry P name) ps = true := by
  simpa only [mdCheck, Prod.mk.injEq, beq_iff_eq] using h

/-- `ObjFacts` from the three parse checks (`elfCheck`, the note payload, `mdCheck`; each one
kernel evaluation) and the facts about the literals (each one evaluation). -/
def ObjFacts.ofCheck {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
    (kdOff : Nat) (specs : List SegSpec) (entryVaddr : Nat) (eoff : BitVec 64) (rsrc3 : Nat)
    (noteOff noteSize : Nat)
    (elf : elfCheck B name = (true, true, kdOff, some (segsOf B specs), B))
    (note : findMetadataNote B = some (fastSlice B noteOff noteSize))
    (md : mdCheck (fastSlice B noteOff noteSize) name ps = (true, some (kargSize ps), true))
    (kdOff_pos : 0 < kdOff)
    (kdIn : ewCodeBase + kdOff + 64 ≤ ewCodeEnd)
    (kd : KernelDescriptor.decode (kdBytesOf B specs (ewCodeBase + kdOff)) =
      ewKd (kargSize ps) eoff rsrc3)
    (entry : BitVec.ofNat 64 (ewCodeBase + kdOff) + eoff = BitVec.ofNat 64 (ewCodeBase + entryVaddr))
    (textIn : ewCodeBase + entryVaddr + 4 * (ewText body).size ≤ ewCodeEnd)
    (words : textWordsOk B specs (ewCodeBase + entryVaddr) (ewText body) = true)
    (lines : linesOk (segsOf B specs) (ewCodeBase + entryVaddr) (ewText body).size = true)
    (specsOk : RjLLVM.Gen.specsOk B specs = true)
    (pagesIn : ({ segments := segsOf B specs } : LaunchImage).codePages.all
      (fun p => ewCodeBase ≤ p && p + 4096 ≤ ewCodeEnd) = true)
    (ksz_pos : 0 < kargSize ps) (ksz_le : kargSize ps ≤ 4096) :
    ObjFacts B name ps body :=
  have h := elfCheck_facts elf
  have hm := mdCheck_facts md
  have he := entryOf_of_note h.2.2.2.2 note name
  { cos := cosOf B, co := coOf B, specs, kdOff, entryVaddr, eoff, rsrc3,
    parse := eq_ok_getOk #[] h.1, target := eq_some_getD emptyCo h.2.1, symbol := h.2.2.1,
    load := h.2.2.2.1, kargAlign := he ▸ hm.1, kargSizeMd := he ▸ hm.2.1, args := he ▸ hm.2.2,
    kdOff_pos, kdIn, kd, entry, textIn, words, lines, specsOk, pagesIn, ksz_pos, ksz_le }

/-! ## The launch -/

namespace ObjFacts

variable {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
variable (F : ObjFacts B name ps body)

/-- The descriptor's address. -/
def ko : Nat := ewCodeBase + F.kdOff

/-- The code segments. -/
def segs : Array Segment := segsOf B F.specs

/-- The admitted dispatch. -/
def entryE : DispatchEntry := ewEntry F.ko (kargSize ps) F.eoff F.rsrc3

/-- The code segments alone. -/
def codeImage : LaunchImage := { segments := F.segs }

/-- The wave. -/
def wave : WaveState (F.entryE.config DeviceConfig.mi455x) :=
  ewWave F.ko (kargSize ps) F.eoff F.rsrc3

/-- The wave's slot. -/
def slot : WaveSlot := ewSlot F.ko (kargSize ps) F.eoff F.rsrc3

/-- The memory image of the launch. -/
def image (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    LaunchImage :=
  imageOfBufs F.segs ewKargAddr (kargBytesOf ps bases args) (ptrBufs ps bases bufs)

/-- The `Loaded` record of the launch. -/
def loaded (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    Loaded :=
  loadedOfBufs (ewInputs B name ps bases bufs args) F.cos F.co F.segs (kargBytesOf ps bases args)
    (ptrBufs ps bases bufs)

/-- The launch. -/
def launchOf (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    Launch :=
  { device := DeviceConfig.mi455x, loaded := F.loaded bases bufs args, entry := F.entryE,
    config := F.entryE.config DeviceConfig.mi455x,
    valid := ewEntry_valid F.ko (kargSize ps) F.eoff F.rsrc3,
    placements := (ewWaves F.ko (kargSize ps) F.eoff F.rsrc3).1,
    waves := (ewWaves F.ko (kargSize ps) F.eoff F.rsrc3).2.1, image := F.image bases bufs args }

/-- The single-wave gfx1250 machine at the first instruction. -/
def state (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    Isa.cdna5.State (F.launchOf bases bufs args).config :=
  { slot := { wave := F.wave }, cu := { mem := (F.launchOf bases bufs args).memSys } }

end ObjFacts

/-! ## The image under the contract -/

section
variable {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
variable (F : ObjFacts B name ps body)
variable {bases : Nat → Nat} {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}

theorem ofNat8_mod (x : Nat) : BitVec.ofNat 8 (x % 256) = BitVec.ofNat 8 x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem byteAt_of_size_le {b : ByteArray} {i : Nat} (h : b.size ≤ i) : byteAt b i = 0 := by
  unfold byteAt
  rw [getElem?_neg b i (by omega)]
  rfl

theorem image_eq (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    F.image bases bufs args =
      { segments := F.segs ++ (#[kernargSeg ewKargAddr (kargBytesOf ps bases args)] ++
        bufferSegs (ptrBufs ps bases bufs)) } := by
  simp only [ObjFacts.image, imageOfBufs, Array.append_assoc]

/-- A buffer segment is `wordsBuf (bufs k)` at `bases k` for a pointer parameter `k`. -/
theorem bufSeg_of_mem {s : Segment} (hs : s ∈ bufferSegs (ptrBufs ps bases bufs)) :
    ∃ k, isPtrAt ps k = true ∧ s.base = bases k ∧ s.bytes = wordsBuf (bufs k) ∧ s.code = false := by
  obtain ⟨h1, h2⟩ := mem_bufferSegs hs
  obtain ⟨k, hk, he⟩ := mem_ptrBufs.mp h1
  simp only [Prod.mk.injEq] at he
  exact ⟨k, hk, he.1, he.2, h2⟩

/-- A code segment ends at the end of the code window. -/
theorem seg_in {s : Segment} (hs : s ∈ F.segs) :
    ewCodeBase ≤ s.base ∧ s.base + s.bytes.size ≤ ewCodeEnd :=
  segsOf_in F.specsOk hs

theorem codeImage_byte (x : Nat) : F.codeImage.byte x = BitVec.ofNat 8 (fileByte B F.specs x) :=
  segsImage_byte F.specsOk x

theorem image_byte_code (h : EWLaunchContract ps bases) {x : Nat} (hx1 : ewCodeBase ≤ x)
    (hx2 : x < ewCodeEnd) : (F.image bases bufs args).byte x = F.codeImage.byte x := by
  rw [image_eq]
  refine byte_append_of_not _ _ fun s hs hc => ?_
  rcases Array.mem_append.mp hs with hs | hs
  · simp only [List.mem_toArray, List.mem_singleton] at hs
    subst hs
    simp only [Covers, kernargSeg, ewKargAddr, ewCodeEnd] at hc hx2
    omega
  · obtain ⟨k, hk, hb, hbs, _⟩ := bufSeg_of_mem hs
    have := h.code k hk
    simp only [Covers, hb, hbs, wordsBuf_size, ewCodeBase, ewCodeEnd] at hc hx1 hx2 this
    omega

theorem image_byte_kernarg (h : EWLaunchContract ps bases) {i : Nat} (hi : i < 4096) :
    (F.image bases bufs args).byte (ewKargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i) := by
  have hsz := kargBytesOf_size ps bases args
  have hle := F.ksz_le
  rw [image_eq]
  have hcode : ∀ s ∈ F.segs, ¬ Covers s (ewKargAddr + i) := fun s hs hc => by
    have := seg_in F hs
    simp only [Covers, ewKargAddr, ewCodeBase, ewCodeEnd] at hc this
    omega
  have hbuf : ∀ s ∈ bufferSegs (ptrBufs ps bases bufs), ¬ Covers s (ewKargAddr + i) :=
    fun s hs hc => by
      obtain ⟨k, hk, hb, hbs, _⟩ := bufSeg_of_mem hs
      have := h.kernarg k hk
      simp only [Covers, hb, hbs, wordsBuf_size, ewKargAddr] at hc this
      omega
  by_cases hik : i < kargSize ps
  · have := byte_of_unique (a := ewKargAddr + i) (A := ewKargAddr) (b := kargBytesOf ps bases args)
      (segs := F.segs ++ (#[kernargSeg ewKargAddr (kargBytesOf ps bases args)] ++
        bufferSegs (ptrBufs ps bases bufs)))
      ⟨kernargSeg ewKargAddr (kargBytesOf ps bases args),
        Array.mem_append.mpr (.inr (Array.mem_append.mpr
          (.inl (List.mem_toArray.mpr (List.mem_singleton_self _))))),
        by simp only [Covers, kernargSeg, hsz]; omega⟩ fun s hs hc => ?_
    · rw [this, Nat.add_sub_cancel_left]
    rcases Array.mem_append.mp hs with hs | hs
    · exact absurd hc (hcode s hs)
    rcases Array.mem_append.mp hs with hs | hs
    · simp only [List.mem_toArray, List.mem_singleton] at hs
      subst hs
      exact ⟨rfl, rfl⟩
    · exact absurd hc (hbuf s hs)
  · rw [byte_of_none, byteAt_of_size_le (by omega)]
    · rfl
    intro s hs hc
    rcases Array.mem_append.mp hs with hs | hs
    · exact hcode s hs hc
    rcases Array.mem_append.mp hs with hs | hs
    · simp only [List.mem_toArray, List.mem_singleton] at hs
      subst hs
      simp only [Covers, kernargSeg, hsz] at hc
      omega
    · exact hbuf s hs hc

theorem image_byte_buf (h : EWLaunchContract ps bases) {k : Nat} (hk : isPtrAt ps k = true)
    {i : Nat} (hi : i < 128) :
    (F.image bases bufs args).byte (bases k + i) = BitVec.ofNat 8 (byteAt (wordsBuf (bufs k)) i) := by
  have hle := F.ksz_le
  have hsz := kargBytesOf_size ps bases args
  have hck := h.code k hk
  have hkk := h.kernarg k hk
  rw [image_eq]
  have hmem : (bases k, wordsBuf (bufs k)) ∈ ptrBufs ps bases bufs := mem_ptrBufs.mpr ⟨k, hk, rfl⟩
  obtain ⟨s0, hs0, hb0, hbs0⟩ := exists_bufferSegs hmem
  have := byte_of_unique (a := bases k + i) (A := bases k) (b := wordsBuf (bufs k))
    (segs := F.segs ++ (#[kernargSeg ewKargAddr (kargBytesOf ps bases args)] ++
      bufferSegs (ptrBufs ps bases bufs)))
    ⟨s0, Array.mem_append.mpr (.inr (Array.mem_append.mpr (.inr hs0))), by simp only [Covers, hb0, hbs0, wordsBuf_size]; omega⟩ fun s hs hc => ?_
  · rw [this, show bases k + i - bases k = i by omega]
  rcases Array.mem_append.mp hs with hs | hs
  · have := seg_in F hs
    simp only [Covers, ewCodeBase, ewCodeEnd] at hc this hck
    omega
  rcases Array.mem_append.mp hs with hs | hs
  · simp only [List.mem_toArray, List.mem_singleton] at hs
    subst hs
    simp only [Covers, kernargSeg, hsz, ewKargAddr] at hc hkk
    omega
  · obtain ⟨j, hj, hb, hbs, _⟩ := bufSeg_of_mem hs
    by_cases hjk : j = k
    · subst hjk; exact ⟨hb, hbs⟩
    · have := h.sep j k hj hk hjk
      simp only [Covers, hb, hbs, wordsBuf_size] at hc
      omega

theorem image_codePages (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) : (F.image bases bufs args).codePages = F.codeImage.codePages := by
  rw [image_eq]
  refine codePages_append_noncode _ _ fun s hs => ?_
  rcases Array.mem_append.mp hs with hs | hs
  · simp only [List.mem_toArray, List.mem_singleton] at hs
    subst hs; rfl
  · obtain ⟨_, _, _, _, hc⟩ := bufSeg_of_mem hs
    exact hc

/-- A byte off the code window is off the code pages. -/
theorem not_codePage {x : Nat} (hx : x < ewCodeBase ∨ ewCodeEnd ≤ x) :
    F.codeImage.codePages.contains (x - x % 4096) = false := by
  cases hc : F.codeImage.codePages.contains (x - x % 4096) with
  | false => rfl
  | true =>
    have hm := List.contains_iff_mem.mp hc
    have := List.all_eq_true.mp F.pagesIn _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨h1, h2⟩ := this
    have h4 := Nat.mod_lt x (show 4096 > 0 by decide)
    have h5 := Nat.mod_le x 4096
    simp only [ewCodeBase, ewCodeEnd] at h1 h2 hx
    omega

end

/-! ## `loadLaunch` and `launch` -/

section
variable {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
variable (F : ObjFacts B name ps body)
variable {bases : Nat → Nat} {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}

theorem ewInputs_check (B : ByteArray) (name : String) (ps : List Param) (bases : Nat → Nat)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    (ewInputs B name ps bases bufs args).check = .ok () := by
  kernel_rfl

theorem ew_loadLaunch (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) :
    loadLaunch (ewInputs B name ps bases bufs args) = .ok (F.loaded bases bufs args) := by
  refine loadLaunch_raw (ewInputs B name ps bases bufs args) (ewInputs_check B name ps bases bufs args)
    rfl F.parse F.target ?_ F.load rfl ?_ F.kargAlign rfl ?_ rfl
  · show F.co.kdOffset name ≠ 0
    rw [F.symbol]; exact Nat.ne_of_gt F.kdOff_pos
  · rw [kargBytesOf_size]; exact Nat.ne_of_gt F.ksz_pos
  · intro p hp
    obtain ⟨k, _, rfl⟩ := mem_ptrBufs.mp hp
    rw [wordsBuf_size]; decide

theorem ko_mod : (ewCodeBase + F.kdOff) % 2 ^ 64 = F.ko := by
  have := F.kdIn
  unfold ObjFacts.ko
  simp only [ewCodeBase, ewCodeEnd] at this ⊢
  omega

theorem loaded_packet (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) : (F.loaded bases bufs args).packet = ewPacket F.ko := by
  show { setup := 1, workgroupSize := ⟨32, 1, 1⟩, gridSize := ⟨32, 1, 1⟩,
         privateSegmentSize := 0, groupSegmentSize := 0,
         kernelObject := (ewCodeBase + F.co.kdOffset name) % 2 ^ 64,
         kernargAddress := ewKargAddr } = ewPacket F.ko
  rw [F.symbol, ko_mod]
  rfl

theorem loaded_kd (h : EWLaunchContract ps bases) :
    (F.loaded bases bufs args).kd = ewKd (kargSize ps) F.eoff F.rsrc3 := by
  show KernelDescriptor.decode ((F.image bases bufs args).read
    ((ewCodeBase + F.co.kdOffset name) % 2 ^ 64) 64) = _
  rw [F.symbol, ko_mod, ← F.kd]
  congr 1
  unfold LaunchImage.read kdBytesOf
  apply congrArg ByteArray.mk
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Array.getElem_range, Array.size_map, Array.size_range] at h1 ⊢
  have := F.kdIn
  unfold ObjFacts.ko
  rw [image_byte_code F h (by omega) (by omega), codeImage_byte]
  apply UInt8.toNat_inj.mp
  simp

/-- `launch` succeeds with `F.launchOf bases bufs args`. -/
theorem ew_launch_ok (h : EWLaunchContract ps bases) :
    launch (ewInputs B name ps bases bufs args) = .ok (F.launchOf bases bufs args) := by
  have hl := ew_loadLaunch F bases bufs args
  have he : admitGfx1250 (ewInputs B name ps bases bufs args).device
      (F.loaded bases bufs args).packet (F.loaded bases bufs args).kd = .ok F.entryE := by
    rw [loaded_packet, loaded_kd F h]
    exact ew_admit _ _ _ _
  have hd : (dispatchWavesOn (ewInputs B name ps bases bufs args).device F.entryE
      (F.loaded bases bufs args).image).2.2 = none := by
    rw [show (ewInputs B name ps bases bufs args).device = DeviceConfig.mi455x from rfl]
    unfold ObjFacts.entryE
    rw [ewDispatch_indep]
    exact ewWaves_err _ _ _ _
  rw [launch_of_loaded (ewInputs B name ps bases bufs args) hl rfl he rfl
    (ewEntry_valid F.ko (kargSize ps) F.eoff F.rsrc3) hd]
  have e1 : ∀ img, dispatchWavesOn (ewInputs B name ps bases bufs args).device F.entryE img =
      ewWaves F.ko (kargSize ps) F.eoff F.rsrc3 := ewDispatch_indep _ _ _ _
  rw [e1]
  rfl

end

/-! ## The machine state -/

section
variable {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
variable (F : ObjFacts B name ps body)
variable {bases : Nat → Nat} {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}

theorem state_vm :
    (F.state bases bufs args).cu.mem.vm =
      { layout := (F.image bases bufs args).legacyLayout,
        mem := (F.image bases bufs args).backing } :=
  rfl

theorem state_get (x : Nat) :
    (F.state bases bufs args).cu.mem.vm.mem.get x = (F.image bases bufs args).byte x := by
  rw [state_vm]
  simp [Backing.get, LaunchImage.backing]

theorem state_idle : RjIsa.Logic.Cdna5.Idle (F.state bases bufs args) :=
  ⟨rfl, ewWave_sleep _ _ _ _, (ewWave_ready _ _ _ _).pend⟩

theorem state_scripted : Scripted (F.state bases bufs args).cu.mem.vm := fun _ => rfl

theorem entry_lt : ewCodeBase + F.entryVaddr < 2 ^ 64 := by
  have := F.textIn
  simp only [ewCodeBase, ewCodeEnd] at this ⊢
  omega

theorem state_loaded (h : EWLaunchContract ps bases) :
    RjIsa.Logic.Cdna5.Loaded (BitVec.ofNat 64 (ewCodeBase + F.entryVaddr)) (ewText body)
      (F.state bases bufs args) := by
  have hb : (BitVec.ofNat 64 (ewCodeBase + F.entryVaddr)).toNat = ewCodeBase + F.entryVaddr := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (entry_lt F)
  have hin := F.textIn
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · rw [hb]
    simp only [ewCodeBase, ewCodeEnd] at hin ⊢
    omega
  · have hw := List.all_eq_true.mp F.words k (List.mem_range.mpr hk)
    simp only [beq_iff_eq] at hw
    rw [getElem!_pos (ewText body) k hk] at hw
    rw [← hw, hb]
    show BitVec.ofNat 32 (leValue ((F.state bases bufs args).cu.mem.vm.mem.getN
      (ewCodeBase + F.entryVaddr + 4 * k) 4)) = _
    congr 2
    unfold Backing.getN
    apply Array.ext (by simp)
    intro j hj _
    simp only [Array.getElem_map, Array.getElem_range, Array.size_map, Array.size_range] at hj ⊢
    rw [state_get, image_byte_code F h (by simp only [ewCodeBase] at hin ⊢; omega)
      (by simp only [ewCodeBase, ewCodeEnd] at hin ⊢; omega), codeImage_byte]
  · have hl := F.lines
    simp only [linesOk, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨hhi, hall⟩ := hl
    refine ⟨show 0 < 4096 by decide, fun x hx1 hx2 => ?_⟩
    rw [hb] at hx1 hx2
    have hx : x < 2 ^ 64 := by omega
    refine ⟨⟨_, legacyLayout_runOf? (F.image bases bufs args) hx, rfl⟩, ?_⟩
    show (F.image bases bufs args).legacyLayout.isCode x = true
    rw [legacyLayout_isCode, image_codePages]
    have := List.all_eq_true.mp hall (x - RjIsa.Logic.MachineLift.lineOf (ewCodeBase + F.entryVaddr))
      (List.mem_range.mpr (by omega))
    rw [show RjIsa.Logic.MachineLift.lineOf (ewCodeBase + F.entryVaddr) +
      (x - RjIsa.Logic.MachineLift.lineOf (ewCodeBase + F.entryVaddr)) = x by omega] at this
    exact this

theorem state_kernarg (h : EWLaunchContract ps bases) {i : Nat} (hi : i < 4096) :
    (F.state bases bufs args).cu.mem.vm.mem.get (ewKargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i) := by
  rw [state_get, image_byte_kernarg F h hi]

theorem state_buf (h : EWLaunchContract ps bases) {k : Nat} (hk : isPtrAt ps k = true) {i : Nat}
    (hi : i < 128) :
    (F.state bases bufs args).cu.mem.vm.mem.get (bases k + i) =
      BitVec.ofNat 8 (byteAt (wordsBuf (bufs k)) i) := by
  rw [state_get, image_byte_buf F h hk hi]

theorem state_kernarg_access {k : AccessKind}
    (hk : k ≠ .execute) {i : Nat} (hi : i < 4096) :
    DataOk (F.state bases bufs args).cu.mem.vm.layout k (ewKargAddr + i) := by
  rw [state_vm]
  refine dataOk_legacy _ hk (by simp only [ewKargAddr]; omega) ?_
  rw [image_codePages]
  exact not_codePage F (Or.inr (by simp only [ewKargAddr, ewCodeEnd]; omega))

theorem state_buf_access (h : EWLaunchContract ps bases) {j : Nat} (hj : isPtrAt ps j = true)
    {k : AccessKind} (hk : k ≠ .execute) {i : Nat} (hi : i < 128) :
    DataOk (F.state bases bufs args).cu.mem.vm.layout k (bases j + i) := by
  have hc := h.code j hj
  have hf := h.fits j hj
  rw [state_vm]
  refine dataOk_legacy _ hk (by omega) ?_
  rw [image_codePages]
  exact not_codePage F (by omega)

end

/-! ## The launch theorem -/

/-- What the launch gives (`ew_launch`): the launch succeeds with one wave at the entry, and the
machine state at the first instruction has the facts the region proofs assume: the configuration
(128 SGPRs, 16 VGPRs), the wave's registers, `ReadyOn`, `Idle`, `Loaded` of the text,
`Scripted`, the kernarg page (the kernarg bytes, then zeros), each parameter's kernarg bytes, the
bytes of each buffer, `DataOk` reads of the kernarg page and `DataOk` reads and writes of every
buffer byte. -/
def EWLaunched {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
    (F : ObjFacts B name ps body) (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) : Prop :=
    let L := F.launchOf bases bufs args
    let s0 := F.wave
    let st0 := F.state bases bufs args
    let m := st0.cu.mem.vm.mem
    launch (ewInputs B name ps bases bufs args) = .ok L ∧
    L.config = RjLLVM.Fill.fillConfig ∧
    L.config = @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs ∧
    L.waves = #[(F.slot, s0)] ∧
    s0.pc = BitVec.ofNat 64 (ewCodeBase + F.entryVaddr) ∧
    s0.readCell (.sgpr 0) = BitVec.ofNat 32 ewKargAddr ∧ s0.readCell (.sgpr 1) = 0 ∧
    (∀ l, l < 32 → s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) ∧
    s0.exec = 0xFFFFFFFF#64 ∧ s0.mode = 0xF0#32 ∧ s0.wait = {} ∧ ReadyOn s0 ∧
    st0 = { slot := { wave := s0 }, cu := { mem := L.memSys } } ∧
    RjIsa.Logic.Cdna5.Idle st0 ∧
    RjIsa.Logic.Cdna5.Loaded (BitVec.ofNat 64 (ewCodeBase + F.entryVaddr)) (ewText body) st0 ∧
    Scripted st0.cu.mem.vm ∧
    (∀ i, i < 4096 →
      m.get (ewKargAddr + i) = BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i)) ∧
    (∀ j off, ps[j]? = some .ptr → (kargOffsets ps)[j]? = some off → ∀ i, i < 8 →
      m.get (ewKargAddr + (off + i)) = BitVec.ofNat 8 (bases j >>> (8 * i))) ∧
    (∀ j off, ps[j]? = some .i32 → (kargOffsets ps)[j]? = some off → ∀ i, i < 4 →
      m.get (ewKargAddr + (off + i)) = BitVec.ofNat 8 ((args j).toNat >>> (8 * i))) ∧
    (∀ k, isPtrAt ps k = true → ∀ i, i < 128 →
      m.get (bases k + i) = BitVec.ofNat 8 (byteAt (wordsBuf (bufs k)) i)) ∧
    (∀ k, isPtrAt ps k = true → ∀ i (hi : i < 128),
      m.get (bases k + i) = BitVec.ofNat 8 ((bufs k ⟨i / 4, by omega⟩).toNat >>> (8 * (i % 4)))) ∧
    (∀ i, i < 4096 → DataOk st0.cu.mem.vm.layout .read (ewKargAddr + i)) ∧
    (∀ k, isPtrAt ps k = true → ∀ i, i < 128 →
      DataOk st0.cu.mem.vm.layout .read (bases k + i) ∧
      DataOk st0.cu.mem.vm.layout .write (bases k + i))

/-- **The launch theorem of the elementwise kernels.** For a code object with `ObjFacts` and
pointers under `EWLaunchContract`, for all buffer contents `bufs` and scalars `args`:
`EWLaunched`. -/
theorem ew_launch {B : ByteArray} {name : String} {ps : List Param} {body : Array (BitVec 32)}
    (F : ObjFacts B name ps body) {bases : Nat → Nat} (h : EWLaunchContract ps bases)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) :
    EWLaunched F bases bufs args := by
  unfold EWLaunched
  have hc : (F.launchOf bases bufs args).config = RjLLVM.Fill.fillConfig :=
    ewEntry_config _ _ _ _
  have hle := F.ksz_le
  refine ⟨ew_launch_ok F h, hc, hc.trans fillConfig_regs, ewWaves_eq F.ko (kargSize ps) F.eoff F.rsrc3,
    (ewWave_pc _ _ _ _).trans F.entry, ewWave_s0 _ _ _ _, ewWave_s1 _ _ _ _,
    fun l hl => ewWave_v0 _ _ _ _ hl, ewWave_exec _ _ _ _, ewWave_mode _ _ _ _,
    ewWave_wait _ _ _ _, ewWave_ready _ _ _ _, rfl, state_idle F, state_loaded F h,
    state_scripted F, fun i hi => state_kernarg F h hi, ?_, ?_,
    fun k hk i hi => state_buf F h hk hi, ?_,
    fun i hi => state_kernarg_access F (by decide) hi,
    fun k hk i hi => ⟨state_buf_access F h hk (by decide) hi, state_buf_access F h hk (by decide) hi⟩⟩
  · intro j off hp ho i hi
    have hlt : off + 8 ≤ kargSize ps := kargOffsets_le hp ho
    rw [state_kernarg F h (by omega), byteAt_kargBytesOf_ptr bases args hp ho hi, ofNat8_mod]
  · intro j off hp ho i hi
    have hlt : off + 4 ≤ kargSize ps := kargOffsets_le hp ho
    rw [state_kernarg F h (by omega), byteAt_kargBytesOf_i32 bases args hp ho hi, ofNat8_mod]
  · intro k hk i hi
    rw [state_buf F h hk hi, byteAt_wordsBuf _ hi, ofNat8_mod]

end RjLLVM.Gen
