-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Launch.Kernarg
import RjLLVM.Gen.Launch.Segs
import RjLLVM.Fill.Config
import RjIsa.Logic.Cdna5.MachineLift
import RjIsa.Logic.Cdna5.Lift.LaunchImage

/-!
# The entry assumption of an elementwise kernel (`AbiEntry`)

`AbiEntry code ps bases bufs args b st` is the machine state at the kernel entry that the AMDGPU
ABI and the loader promise, for the instruction words `code` (the common prologue, the body,
`s_endpgm`: `RjLLVM.Gen.ewText`), the parameter list `ps`, the pointer bases `bases`, the buffer
words `bufs` and the scalars `args`. `b` is the address of the first word of `code`; `st` is the
single-wave gfx1250 machine (`WaveConfig.gfx1250R` at `RjLLVM.ISA.fillRegs`: 128 SGPRs, 16 VGPRs).

The assumption does not name an ELF file, a code object or the loader. It is a **trusted
component** of the certificates of type `RjLLVM.Strict.StrictAsm`: their claim holds for every
machine state that meets it. The ELF encoding, the loader and the kernel descriptor are assumed to
give such a state; that is not proved here.

## The facts (the fields)

They are the facts that the launch theorem of the ELF path gives (`RjLLVM.Gen.EWLaunched`,
`RjLLVM.Gen.ew_launch`), stated without the code object:

* `codeIn`: the code is in the code window `[ewCodeBase, ewCodeEnd)` (`0x10000` to `0x20000`);
* `pc`: the PC is `b`;
* `loaded`: the words of `code` are the little-endian bytes of memory at `b`, on code pages in an
  executable page run (`RjIsa.Logic.Cdna5.Loaded`);
* `s0`, `s1`: `s[0:1]` is the kernarg address `ewKargAddr` (`0x400000`);
* `v0`: VGPR 0 of lane `l` is `l` (the work-item id), for the 32 lanes;
* `exec`: EXEC is all ones; `mode`: MODE is `0xF0`; `wait`: the wait counters are empty;
* `ready`: `RjLLVM.Fill.ReadyOn` (the wave can issue, VGPR MSB mode 0, the write mask covers EXEC,
  no pending memory trap);
* `idle`: no retained memory request, no sleep, no pending memory trap;
* `scripted`: the address space completes every data access;
* `kernarg`: the 4096 bytes of the kernarg page at `ewKargAddr` are the encoding of the arguments
  `kargBytesOf ps bases args` (each parameter at its offset, little-endian, then zeros);
  `kargPtr`, `kargI32` and `kargRsrc` state the same per parameter (`kargRsrc`: the 16 bytes of
  the V# `rsrcVal (bases k)` of a buffer resource parameter);
* `buf`: the 128 bytes at `bases k` of each pointer parameter `k` are the 32 words `bufs k`,
  little-endian;
* `kargOk`: every byte of the kernarg page may be read (`DataOk`: mapped, readable, not a code
  page); `bufOk`: every buffer byte may be read and written.

The address layout of the buffers (alignment, no null pointer, no overlap with the code window,
the kernarg page or another buffer) is the contract `EWLaunchContract`, a separate premise.

## Satisfiable

`abiEntry_sat`: for every code of at most `(ewCodeEnd - ewCodeBase - 128) / 4` words, every
parameter list with at most 4096 kernarg bytes, and every input of the contract, some machine
state meets `AbiEntry` (`satState`: the code at `ewCodeBase`, the kernarg page, the buffers, the
dispatched wave `ewWave`). So a claim for every state that meets it is not vacuous.

The ELF path is a special case: `RjLLVM.Gen.ew_launch_abiEntry` shows that the launched state of
every code object with `ObjFacts` meets `AbiEntry` for its text.
-/

namespace RjLLVM.Gen

open RjIsa RjIsa.Launch RjIsa.Mem RjIsa.Machine RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.Fill (ReadyOn)

set_option maxRecDepth 100000
set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The contract of the pointers -/

/-- What the launch theorem assumes about the pointers: the pointers are 4-byte aligned, not
null, below `2^64 - 128`, pairwise 128 bytes apart, and off the code window
`[ewCodeBase, ewCodeEnd)` and the kernarg page. The buffer of a buffer resource parameter is
below `2^57` (the 57-bit base of its V#); the launch writes the V# `rsrcVal (bases k)` of the
contract's descriptor (`num_records = 128`, stride 0, no swizzle, `OOB_SELECT` 0, type 0) as its
kernarg bytes (`kargBytesOf`). -/
structure EWLaunchContract (ps : List Param) (bases : Nat → Nat) : Prop where
  align : ∀ k, isPtrAt ps k = true → bases k % 4 = 0
  nonnull : ∀ k, isPtrAt ps k = true → bases k ≠ 0
  fits : ∀ k, isPtrAt ps k = true → bases k + 128 ≤ 2 ^ 64
  code : ∀ k, isPtrAt ps k = true → bases k + 128 ≤ ewCodeBase ∨ ewCodeEnd ≤ bases k
  kernarg : ∀ k, isPtrAt ps k = true → bases k + 128 ≤ ewKargAddr ∨ ewKargAddr + 4096 ≤ bases k
  sep : ∀ j k, isPtrAt ps j = true → isPtrAt ps k = true → j ≠ k →
    bases j + 128 ≤ bases k ∨ bases k + 128 ≤ bases j
  rsrc57 : ∀ k, isRsrcAt ps k = true → bases k + 128 ≤ 2 ^ 57

/-! ## The entry assumption -/

/-- **The entry assumption** (module docstring). -/
structure AbiEntry (code : Array (BitVec 32)) (ps : List Param) (bases : Nat → Nat)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Nat)
    (st : Isa.cdna5.State cfg) : Prop where
  codeIn : ewCodeBase ≤ b ∧ b + 4 * code.size ≤ ewCodeEnd
  pc : st.slot.wave.pc = BitVec.ofNat 64 b
  loaded : RjIsa.Logic.Cdna5.Loaded (BitVec.ofNat 64 b) code st
  s0 : st.slot.wave.readCell (.sgpr 0) = BitVec.ofNat 32 ewKargAddr
  s1 : st.slot.wave.readCell (.sgpr 1) = 0
  v0 : ∀ l, l < 32 → st.slot.wave.readCell (.vgpr 0 l) = BitVec.ofNat 32 l
  exec : st.slot.wave.exec = 0xFFFFFFFF#64
  mode : st.slot.wave.mode = 0xF0#32
  wait : st.slot.wave.wait = {}
  ready : ReadyOn st.slot.wave
  idle : RjIsa.Logic.Cdna5.Idle st
  scripted : Scripted st.cu.mem.vm
  kernarg : ∀ i, i < 4096 →
    st.cu.mem.vm.mem.get (ewKargAddr + i) = BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i)
  kargPtr : ∀ j off, ps[j]? = some .ptr → (kargOffsets ps)[j]? = some off → ∀ i, i < 8 →
    st.cu.mem.vm.mem.get (ewKargAddr + (off + i)) = BitVec.ofNat 8 (bases j >>> (8 * i))
  kargI32 : ∀ j off, ps[j]? = some .i32 → (kargOffsets ps)[j]? = some off → ∀ i, i < 4 →
    st.cu.mem.vm.mem.get (ewKargAddr + (off + i)) = BitVec.ofNat 8 ((args j).toNat >>> (8 * i))
  kargRsrc : ∀ j off, ps[j]? = some .rsrc → (kargOffsets ps)[j]? = some off → ∀ i, i < 16 →
    st.cu.mem.vm.mem.get (ewKargAddr + (off + i)) = BitVec.ofNat 8 (rsrcVal (bases j) >>> (8 * i))
  buf : ∀ k, isPtrAt ps k = true → ∀ i (hi : i < 128),
    st.cu.mem.vm.mem.get (bases k + i) =
      BitVec.ofNat 8 ((bufs k ⟨i / 4, by omega⟩).toNat >>> (8 * (i % 4)))
  kargOk : ∀ i, i < 4096 → DataOk st.cu.mem.vm.layout .read (ewKargAddr + i)
  bufOk : ∀ k, isPtrAt ps k = true → ∀ i, i < 128 →
    DataOk st.cu.mem.vm.layout .read (bases k + i) ∧ DataOk st.cu.mem.vm.layout .write (bases k + i)

/-! ## Byte lemmas -/

theorem ofNat8_mod (x : Nat) : BitVec.ofNat 8 (x % 256) = BitVec.ofNat 8 x := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- The kernarg page gives the bytes of each pointer parameter, when the kernarg bytes fit in the
page. -/
theorem kargPtr_of_page {m : Nat → BitVec 8} {ps : List Param} {bases : Nat → Nat}
    {args : Nat → BitVec 32} (hks : kargSize ps ≤ 4096)
    (h : ∀ i, i < 4096 → m (ewKargAddr + i) = BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i))
    {j off : Nat} (hp : ps[j]? = some .ptr) (ho : (kargOffsets ps)[j]? = some off) {i : Nat}
    (hi : i < 8) : m (ewKargAddr + (off + i)) = BitVec.ofNat 8 (bases j >>> (8 * i)) := by
  have hlt : off + 8 ≤ kargSize ps := kargOffsets_le hp ho
  rw [h _ (by omega), byteAt_kargBytesOf_ptr bases args hp ho hi, ofNat8_mod]

/-- The kernarg page gives the bytes of each `i32` parameter, when the kernarg bytes fit in the
page. -/
theorem kargI32_of_page {m : Nat → BitVec 8} {ps : List Param} {bases : Nat → Nat}
    {args : Nat → BitVec 32} (hks : kargSize ps ≤ 4096)
    (h : ∀ i, i < 4096 → m (ewKargAddr + i) = BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i))
    {j off : Nat} (hp : ps[j]? = some .i32) (ho : (kargOffsets ps)[j]? = some off) {i : Nat}
    (hi : i < 4) : m (ewKargAddr + (off + i)) = BitVec.ofNat 8 ((args j).toNat >>> (8 * i)) := by
  have hlt : off + 4 ≤ kargSize ps := kargOffsets_le hp ho
  rw [h _ (by omega), byteAt_kargBytesOf_i32 bases args hp ho hi, ofNat8_mod]

/-- The kernarg page gives the bytes of the V# of each buffer resource parameter, when the
kernarg bytes fit in the page. -/
theorem kargRsrc_of_page {m : Nat → BitVec 8} {ps : List Param} {bases : Nat → Nat}
    {args : Nat → BitVec 32} (hks : kargSize ps ≤ 4096)
    (h : ∀ i, i < 4096 → m (ewKargAddr + i) = BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i))
    {j off : Nat} (hp : ps[j]? = some .rsrc) (ho : (kargOffsets ps)[j]? = some off) {i : Nat}
    (hi : i < 16) : m (ewKargAddr + (off + i)) = BitVec.ofNat 8 (rsrcVal (bases j) >>> (8 * i)) := by
  have hlt : off + 16 ≤ kargSize ps := kargOffsets_le hp ho
  rw [h _ (by omega), byteAt_kargBytesOf_rsrc bases args hp ho hi, ofNat8_mod]

/-! ## A state that meets the assumption -/

/-- The pointer parameter whose 128-byte window holds `x` (the first one). -/
def satBuf? (ps : List Param) (bases : Nat → Nat) (x : Nat) : Option Nat :=
  (List.range ps.length).find? fun k =>
    isPtrAt ps k && (decide (bases k ≤ x) && decide (x < bases k + 128))

/-- Byte `x` of the entry memory of `satState`: the code at `b`, the kernarg page, the buffers,
zero elsewhere. -/
def satByte (code : Array (BitVec 32)) (ps : List Param) (bases : Nat → Nat)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b x : Nat) : BitVec 8 :=
  if b ≤ x ∧ x < b + 4 * code.size then RjIsa.Logic.MachineLift.codeByte code (x - b)
  else if ewKargAddr ≤ x ∧ x < ewKargAddr + 4096 then
    BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) (x - ewKargAddr))
  else match satBuf? ps bases x with
    | some k => BitVec.ofNat 8 (byteAt (wordsBuf (bufs k)) (x - bases k))
    | none => 0

/-- The code window as one executable code segment: its pages are the code pages of the layout
of `satState`. -/
def satImage : LaunchImage :=
  { segments := #[Segment.mk "code" ewCodeBase ByteArray.empty (ewCodeEnd - ewCodeBase)
      { executable := true } true] }

/-- A machine state that meets `AbiEntry` (`abiEntry_sat`): the dispatched wave at `b` and the
memory `satByte`, in the legacy layout of `satImage` (every address mapped; the code window is
code). -/
def satState (code : Array (BitVec 32)) (ps : List Param) (bases : Nat → Nat)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b : Nat) :
    Isa.cdna5.State cfg :=
  { slot := { wave := ewWave b 0 0#64 0 },
    cu := { mem := { vm := { layout := satImage.legacyLayout,
                             mem := { init := satByte code ps bases bufs args b } },
                     lds := #[] } } }

theorem satImage_codePages :
    satImage.codePages = (List.range 16).map fun j => ewCodeBase + 4096 * j := by
  decide

/-- A byte is on a code page of `satImage` exactly when it is in the code window. -/
theorem satImage_isCode (x : Nat) :
    satImage.codePages.contains (x - x % 4096) = decide (ewCodeBase ≤ x ∧ x < ewCodeEnd) := by
  rw [satImage_codePages]
  have h4 := Nat.mod_lt x (show 4096 > 0 by decide)
  have h5 := Nat.mod_le x 4096
  by_cases hx : ewCodeBase ≤ x ∧ x < ewCodeEnd
  · rw [decide_eq_true hx]
    apply List.contains_iff_mem.mpr
    refine List.mem_map.mpr ⟨(x - ewCodeBase) / 4096, List.mem_range.mpr ?_, ?_⟩ <;>
      simp only [ewCodeBase, ewCodeEnd] at hx ⊢ <;> omega
  · rw [decide_eq_false hx]
    cases hc : ((List.range 16).map fun j => ewCodeBase + 4096 * j).contains (x - x % 4096) with
    | false => rfl
    | true =>
      obtain ⟨j, hj, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hc)
      have := List.mem_range.mp hj
      simp only [ewCodeBase, ewCodeEnd] at hx he
      omega

theorem satBuf?_eq {ps : List Param} {bases : Nat → Nat} (hc : EWLaunchContract ps bases)
    {k : Nat} (hk : isPtrAt ps k = true) {x : Nat} (h1 : bases k ≤ x) (h2 : x < bases k + 128) :
    satBuf? ps bases x = some k := by
  have hlt : k < ps.length := by
    unfold isPtrAt at hk
    rcases h : ps[k]? with _ | p
    · simp [h] at hk
    · exact (List.getElem?_eq_some_iff.mp h).1
  have hs : (satBuf? ps bases x).isSome := by
    unfold satBuf?
    rw [List.find?_isSome]
    exact ⟨k, List.mem_range.mpr hlt, by simp [hk, h1, h2]⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
  have := List.find?_some hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨hjp, hj1, hj2⟩ := this
  rw [hj]
  by_cases hjk : j = k
  · rw [hjk]
  · rcases hc.sep j k hjp hk hjk with h | h <;> omega

theorem satState_get (code : Array (BitVec 32)) (ps : List Param) (bases : Nat → Nat)
    (bufs : Nat → Fin 32 → BitVec 32) (args : Nat → BitVec 32) (b x : Nat) :
    (satState code ps bases bufs args b).cu.mem.vm.mem.get x = satByte code ps bases bufs args b x := by
  simp [satState, Backing.get]

section Sat

variable {code : Array (BitVec 32)} {ps : List Param} {bases : Nat → Nat}
  {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32}
  (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize ps ≤ 4096)
  (hc : EWLaunchContract ps bases)

include hcs in
theorem satState_kernarg {i : Nat} (hi : i < 4096) :
    (satState code ps bases bufs args ewCodeBase).cu.mem.vm.mem.get (ewKargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytesOf ps bases args) i) := by
  rw [satState_get, satByte, if_neg (by simp only [ewCodeBase, ewKargAddr, ewCodeEnd] at hcs ⊢; omega),
    if_pos (by omega), Nat.add_sub_cancel_left]

include hcs hc in
theorem satState_buf {k : Nat} (hk : isPtrAt ps k = true) {i : Nat} (hi : i < 128) :
    (satState code ps bases bufs args ewCodeBase).cu.mem.vm.mem.get (bases k + i) =
      BitVec.ofNat 8 ((bufs k ⟨i / 4, by omega⟩).toNat >>> (8 * (i % 4))) := by
  have hck := hc.code k hk
  have hkk := hc.kernarg k hk
  rw [satState_get, satByte,
    if_neg (by simp only [ewCodeBase, ewCodeEnd] at hcs hck ⊢; omega),
    if_neg (by simp only [ewKargAddr] at hkk ⊢; omega),
    satBuf?_eq hc hk (by omega) (by omega)]
  simp only
  rw [show bases k + i - bases k = i by omega, byteAt_wordsBuf _ hi, ofNat8_mod]

theorem satState_dataOk {k : AccessKind} (hk : k ≠ .execute) {x : Nat} (hx : x < 2 ^ 64)
    (hw : x < ewCodeBase ∨ ewCodeEnd ≤ x) :
    DataOk (satState code ps bases bufs args ewCodeBase).cu.mem.vm.layout k x := by
  refine dataOk_legacy satImage hk hx ?_
  rw [satImage_isCode]
  simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]
  omega

include hcs in
theorem satState_loaded :
    RjIsa.Logic.Cdna5.Loaded (BitVec.ofNat 64 ewCodeBase) code
      (satState code ps bases bufs args ewCodeBase) := by
  have hb : (BitVec.ofNat 64 ewCodeBase).toNat = ewCodeBase := rfl
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · rw [hb]; simp only [ewCodeBase, ewCodeEnd] at hcs ⊢; omega
  · refine RjIsa.Logic.MachineLift.wordAt_of_bytes fun i hi => ?_
    show (satState code ps bases bufs args ewCodeBase).cu.mem.vm.mem.get _ = _
    rw [satState_get, satByte, hb, if_pos (by omega),
      show ewCodeBase + 4 * k + i - ewCodeBase = 4 * k + i by omega,
      RjIsa.Logic.MachineLift.codeByte_at code hk hi]
  · refine ⟨show 0 < 4096 by decide, fun x hx1 hx2 => ?_⟩
    rw [hb] at hx1 hx2
    simp only [RjIsa.Logic.MachineLift.lineOf] at hx1 hx2
    have hx : x < 2 ^ 64 := by simp only [ewCodeBase, ewCodeEnd] at hcs hx2; omega
    refine ⟨⟨_, legacyLayout_runOf? satImage hx, rfl⟩, ?_⟩
    show satImage.legacyLayout.isCode x = true
    rw [legacyLayout_isCode, satImage_isCode]
    simp only [decide_eq_true_eq]
    simp only [ewCodeBase, ewCodeEnd] at hcs hx1 hx2 ⊢
    omega

include hcs hks hc in
/-- `satState` meets the entry assumption. -/
theorem satState_abiEntry :
    AbiEntry code ps bases bufs args ewCodeBase (satState code ps bases bufs args ewCodeBase) where
  codeIn := ⟨Nat.le_refl _, by simp only [ewCodeBase, ewCodeEnd] at hcs ⊢; omega⟩
  pc := (ewWave_pc _ _ _ _).trans (BitVec.add_zero _)
  loaded := satState_loaded hcs
  s0 := ewWave_s0 _ _ _ _
  s1 := ewWave_s1 _ _ _ _
  v0 := fun _ hl => ewWave_v0 _ _ _ _ hl
  exec := ewWave_exec _ _ _ _
  mode := ewWave_mode _ _ _ _
  wait := ewWave_wait _ _ _ _
  ready := ewWave_ready _ _ _ _
  idle := ⟨rfl, ewWave_sleep _ _ _ _, (ewWave_ready _ _ _ _).pend⟩
  scripted := fun _ => rfl
  kernarg := fun _ hi => satState_kernarg hcs hi
  kargPtr := fun _ _ hp ho _ hi => kargPtr_of_page hks (fun _ hi => satState_kernarg hcs hi) hp ho hi
  kargI32 := fun _ _ hp ho _ hi => kargI32_of_page hks (fun _ hi => satState_kernarg hcs hi) hp ho hi
  kargRsrc := fun _ _ hp ho _ hi =>
    kargRsrc_of_page hks (fun _ hi => satState_kernarg hcs hi) hp ho hi
  buf := fun _ hk _ hi => satState_buf hcs hc hk hi
  kargOk := fun _ hi => satState_dataOk (by decide)
    (by simp only [ewKargAddr]; omega) (Or.inr (by simp only [ewKargAddr, ewCodeEnd]; omega))
  bufOk := fun k hk _ hi => by
    have hf := hc.fits k hk
    have hck := hc.code k hk
    exact ⟨satState_dataOk (by decide) (by omega) (by omega),
      satState_dataOk (by decide) (by omega) (by omega)⟩

end Sat

/-- **The entry assumption is satisfiable** for every code of at most
`(ewCodeEnd - ewCodeBase - 128) / 4` words, every parameter list with at most 4096 kernarg bytes,
and every input of the contract. -/
theorem abiEntry_sat {code : Array (BitVec 32)} {ps : List Param}
    (hcs : 4 * code.size + 128 ≤ ewCodeEnd - ewCodeBase) (hks : kargSize ps ≤ 4096)
    {bases : Nat → Nat} (hc : EWLaunchContract ps bases) (bufs : Nat → Fin 32 → BitVec 32)
    (args : Nat → BitVec 32) :
    ∃ b st, AbiEntry code ps bases bufs args b st :=
  ⟨_, _, satState_abiEntry (bufs := bufs) (args := args) hcs hks hc⟩

end RjLLVM.Gen
