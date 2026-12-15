-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Entry
import RjLLVM.Gen.Vec.Foot
import RjIsa.Logic.Cdna5.Lift.Compose

/-!
# The contract, the entry assumption and the target obligation of the vector class

The elementwise class fixes every buffer at 128 bytes, 4-byte aligned, with 32 words of content
(`EWLaunchContract`, `AbiEntry`). The vector class gives each pointer parameter `k` its own
layout `bv k : VBuf` (`size_bytes`, `align`) and byte content `mem k n`:

* `VLaunchContract ps bv bases`: `EWLaunchContract` with the size and the alignment of each
  buffer from `bv` (`vLaunch_ew`: with `VBuf.ew` for every buffer it is `EWLaunchContract`);
* `VAbiEntry code ps bv bases mem args b st`: `AbiEntry` with the bytes `mem k n`, `n < size`, of
  each buffer (`AbiEntry.toV`: every state of `AbiEntry` meets it with the bytes of the words);
* `VTgtOk code ps bv stores`: **the target obligation**. For every input of the contract and every
  state of the entry assumption, the machine reaches a halt, every finished run reaches the same
  halt, byte `n` of buffer `k` at the halt is `outByte stores mem args k n`, and every byte outside
  the buffers is the entry byte. Track B proves it for the stores `stores` that its analysis
  gives; the join (`VJoinOk`) and the source side (Track A) use it as it is.

The vector class has no buffer resource parameters (the V# of `rsrcVal` is for a 128-byte buffer);
the fields `kargRsrc` and `rsrc57` stay so that the structures match the elementwise ones.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec

open RjIsa RjIsa.Launch RjIsa.Mem RjIsa.Machine RjIsa.Exec RjIsa.Logic RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift (mstep noExit)
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.Fill (ReadyOn)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs

set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The contract of the pointers -/

/-- **The launch contract of the vector class**: as `EWLaunchContract`, with the size and the
alignment of buffer `k` from `bv k`. -/
structure VLaunchContract (ps : List Param) (bv : Nat → VBuf) (bases : Nat → Nat) : Prop where
  align : ∀ k, isPtrAt ps k = true → bases k % (bv k).align = 0
  nonnull : ∀ k, isPtrAt ps k = true → bases k ≠ 0
  fits : ∀ k, isPtrAt ps k = true → bases k + (bv k).size ≤ 2 ^ 64
  code : ∀ k, isPtrAt ps k = true → bases k + (bv k).size ≤ ewCodeBase ∨ ewCodeEnd ≤ bases k
  kernarg : ∀ k, isPtrAt ps k = true →
    bases k + (bv k).size ≤ ewKargAddr ∨ ewKargAddr + 4096 ≤ bases k
  sep : ∀ j k, isPtrAt ps j = true → isPtrAt ps k = true → j ≠ k →
    bases j + (bv j).size ≤ bases k ∨ bases k + (bv k).size ≤ bases j
  rsrc57 : ∀ k, isRsrcAt ps k = true → bases k + (bv k).size ≤ 2 ^ 57

/-- **The vector contract with 128-byte, 4-aligned buffers is the elementwise contract.** -/
theorem vLaunch_ew (ps : List Param) (bases : Nat → Nat) :
    VLaunchContract ps (fun _ => VBuf.ew) bases ↔ EWLaunchContract ps bases :=
  ⟨fun h => ⟨h.align, h.nonnull, h.fits, h.code, h.kernarg, h.sep, h.rsrc57⟩,
   fun h => ⟨h.align, h.nonnull, h.fits, h.code, h.kernarg, h.sep, h.rsrc57⟩⟩

/-! ## The entry assumption -/

/-- **The entry assumption of the vector class**: `AbiEntry` with the bytes `mem k n` of buffer
`k`, `n < (bv k).size`. -/
structure VAbiEntry (code : Array (BitVec 32)) (ps : List Param) (bv : Nat → VBuf)
    (bases : Nat → Nat) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b : Nat)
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
  buf : ∀ k, isPtrAt ps k = true → ∀ n, n < (bv k).size →
    st.cu.mem.vm.mem.get (bases k + n) = mem k n
  kargOk : ∀ i, i < 4096 → DataOk st.cu.mem.vm.layout .read (ewKargAddr + i)
  bufOk : ∀ k, isPtrAt ps k = true → ∀ n, n < (bv k).size →
    DataOk st.cu.mem.vm.layout .read (bases k + n) ∧ DataOk st.cu.mem.vm.layout .write (bases k + n)

/-- The bytes of the 32 words of each buffer (little-endian), 0 past byte 127. -/
def wordBytes (bufs : Nat → Fin 32 → BitVec 32) (k n : Nat) : BitVec 8 :=
  if h : n < 128 then BitVec.ofNat 8 ((bufs k ⟨n / 4, by omega⟩).toNat >>> (8 * (n % 4))) else 0

/-- **Every state of the elementwise entry assumption meets the vector one**, with 128-byte
buffers and the bytes of the words. -/
theorem AbiEntry.toV {code : Array (BitVec 32)} {ps : List Param} {bases : Nat → Nat}
    {bufs : Nat → Fin 32 → BitVec 32} {args : Nat → BitVec 32} {b : Nat}
    {st : Isa.cdna5.State cfg} (h : AbiEntry code ps bases bufs args b st) :
    VAbiEntry code ps (fun _ => VBuf.ew) bases (wordBytes bufs) args b st where
  codeIn := h.codeIn
  pc := h.pc
  loaded := h.loaded
  s0 := h.s0
  s1 := h.s1
  v0 := h.v0
  exec := h.exec
  mode := h.mode
  wait := h.wait
  ready := h.ready
  idle := h.idle
  scripted := h.scripted
  kernarg := h.kernarg
  kargPtr := h.kargPtr
  kargI32 := h.kargI32
  kargRsrc := h.kargRsrc
  buf := fun k hk n hn => by
    have hn' : n < 128 := hn
    rw [h.buf k hk n hn']; simp only [wordBytes, hn', ↓reduceDIte]
  kargOk := h.kargOk
  bufOk := fun k hk n hn => h.bufOk k hk n hn

/-! ## The target obligation -/

/-- **The target obligation** (module docstring): the machine from every state of the entry
assumption halts, all its finished runs end in that halt, the buffer bytes at the halt are
`outByte stores`, and the bytes outside the buffers do not change. -/
def VTgtOk (code : Array (BitVec 32)) (ps : List Param) (bv : Nat → VBuf)
    (stores : List VStore) : Prop :=
  ∀ (bases : Nat → Nat) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (b : Nat)
    (st : Isa.cdna5.State cfg),
    VLaunchContract ps bv bases → VAbiEntry code ps bv bases mem args b st →
    ∀ inp : Inputs, (∀ k, inp.releases k = []) →
      ∃ v, Reach (mstep cfg Table.forms5 inp) noExit st (.halt v) ∧
        (∀ o, Reach (mstep cfg Table.forms5 inp) noExit st o → o.Done → o = .halt v) ∧
        (∀ k, isPtrAt ps k = true → ∀ n, n < (bv k).size →
          v.cu.mem.vm.mem.get (bases k + n) = outByte stores mem args k n) ∧
        (∀ x, (∀ k, isPtrAt ps k = true → x < bases k ∨ bases k + (bv k).size ≤ x) →
          v.cu.mem.vm.mem.get x = st.cu.mem.vm.mem.get x)

/-- **The join moves the target obligation to the source's stores**: with `VJoinOk`, the halt
of `VTgtOk code ps bv tgt` has the bytes of `outByte src`. -/
theorem VTgtOk.of_join {code : Array (BitVec 32)} {ps : List Param} {bv : Nat → VBuf}
    {src tgt : List VStore} (ht : VTgtOk code ps bv tgt) (hj : VJoinOk ps bv src tgt) :
    VTgtOk code ps bv src := by
  intro bases mem args b st hc hE inp hinp
  obtain ⟨v, h1, h2, h3, h4⟩ := ht bases mem args b st hc hE inp hinp
  exact ⟨v, h1, h2, fun k hk n hn => (h3 k hk n hn).trans (hj mem args k n hk hn).symm, h4⟩

end RjLLVM.Gen.Vec
