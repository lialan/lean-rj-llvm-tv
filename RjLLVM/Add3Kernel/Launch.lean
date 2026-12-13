-- SPDX-License-Identifier: MIT
import RjLLVM.Add3Kernel.Code
import RjLLVM.Add3Kernel.Parse
import RjIsa.Logic.Cdna5.Lift.LaunchBuffers
import RjLLVM.ISA.FillRegs
import RjLLVM.Fill.Launch
import RjIsa.Machine.Cdna5.Isa
import RjIsa.Logic.Cdna5.MachineLift
import RjIsa.Logic.Examples.Cdna5.Common

/-!
# `add3_i32`: the launch theorem

For all addresses `Ad Aa Ab Ac` and buffers `bd ba bb bc` that meet `Contract`,
`launch (add3Inputs Ad Aa Ab Ac bd ba bb bc)` succeeds with `add3Launch Ad Aa Ab Ac bd ba bb bc`
(`add3_launch_ok`): one wave `add3Wave` at the entry PC `0x11600`, with `s[0:1]` the kernarg
address, `v0` lane `l` equal to `l`, EXEC all 32 lanes, MODE `0xF0` and the wait counters 0; its
memory holds the kernarg bytes at `0x400000` (the four pointers), each buffer `bX` at `AX` and the
text of `add3_i32` (`textCode`) at the entry PC on a code page. `add3_launch` collects the facts
the later proofs need.

## The contract

For each buffer `bX` at `AX` (`BufOk`):

* `AX % 4 = 0`, `bX.size = 128` (32 lanes of 4 bytes), `AX + 128 ≤ 2^64`;
* `[AX, AX + 128)` does not meet the code object's pages `[0x10000, 0x13000)` (`codeBase` to
  `codeEnd`: the three PT_LOADs, the descriptor at `0x105C0` and the text page `0x11000`);
* `[AX, AX + 128)` does not meet the kernarg page `[0x400000, 0x401000)`.

The four ranges `[AX, AX + 128)` are pairwise disjoint.

The image is the code segments, the kernarg segment, then the buffers in argument order (`d`,
`a`, `b`, `c`); a later segment wins on a byte that two segments cover, but under the contract no
two segments cover the same byte. The descriptor asks for no private segment
(`add3Entry.privateSegmentFixedSize = 0`), so `Loaded.admit` adds no scratch pool segment.

## The wave configuration

The descriptor is the one of `fill_i32` but for the kernarg size (32): the launch's wave
configuration `add3Config` is wave32 gfx1250 with 128 SGPRs, 16 VGPRs and the CU's 128-word SGPR
block. It is `RjLLVM.Fill.fillConfig` (`add3Config_eq_fill`) and `WaveConfig.gfx1250R` at
`RjLLVM.ISA.fillRegs` (`add3Launch_config_regs`). As for `fill_i32`, it is not
`RjIsa.Logic.Examples.Cdna5.cfg`; `add3_launch` gives the four fields of `Ready` as
`RjLLVM.Fill.ReadyOn`.
-/

namespace RjLLVM.Add3Kernel

open RjIsa RjIsa.Launch RjIsa.Mem RjIsa.Machine RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.MachineMem (Scripted DataOk)
open RjLLVM.Fill (ReadyOn)

set_option maxRecDepth 100000

/-! ## Constants of the launch -/

/-- The end of the code object's mapped range: PT_LOAD 2 ends at `0x12800 + 0x800`. -/
def codeEnd : Nat := 0x13000

/-- The kernel descriptor at `0x105C0`. -/
def add3Kd : KernelDescriptor :=
  { groupSegmentFixedSize := 0, privateSegmentFixedSize := 0, kernargSize := 32,
    entryOffset := 0x1040#64, rsrc3 := 16, rsrc1 := 3222208512, rsrc2 := 132,
    codeProperties := 1032, kernargPreload := 0 }

/-- The address of the kernel descriptor (`kernel_object` of the packet). -/
def kernelObject : Nat := 0x105C0

/-- The AQL packet. -/
def add3Packet : AqlPacket :=
  { setup := 1, workgroupSize := ⟨32, 1, 1⟩, gridSize := ⟨32, 1, 1⟩, privateSegmentSize := 0,
    groupSegmentSize := 0, kernelObject := kernelObject, kernargAddress := kernargAddr }

/-- The admitted dispatch. -/
def add3Entry : DispatchEntry :=
  { dispatchId := 1, kernelObject := kernelObject, kd := add3Kd, entryPc := 0x11600#64,
    waveSize := 32, wfsPerWg := 1, totalWgs := 1, gridSize := ⟨32, 1, 1⟩,
    gridWgs := ⟨1, 1, 1⟩, workgroupSize := ⟨32, 1, 1⟩, sgprsPerWf := 128, vgprsPerWf := 16,
    accumVgprBase := 0, numUserSgprs := 2, kernargAddr := kernargAddr, kernargSize := 32,
    privateSegmentFixedSize := 0, groupSegmentFixedSize := 0, initialMode := 0xf0#32,
    scratchBacking := 0, queuePacketId := 0, queueId := 1, processId := 0,
    clusterSize := ⟨1, 1, 1⟩, clusterCount := ⟨1, 1, 1⟩, gridYzValid := false,
    namedBarriers := 0, scratchWaveLimitPerSe := none }

/-- The wave configuration of the launch. -/
def add3Config : WaveConfig :=
  { arch := .gfx1250, waveSize := .w32, numSgprs := 128, numVgprs := 16, accumOffset := 0,
    semantics := .compatibility, hostFlags := 0, sgprsPerWf := some 128 }

theorem add3Entry_config : add3Entry.config DeviceConfig.mi455x = add3Config := by decide

theorem add3Config_valid : (add3Entry.config DeviceConfig.mi455x).Valid := by decide

/-- The configuration is the one of the `fill_i32` launch. -/
theorem add3Config_eq_fill : add3Config = RjLLVM.Fill.fillConfig := rfl

/-- The launch's configuration is not the one of the MemLift theorems. -/
theorem add3Config_ne_cfg : add3Config ≠ RjIsa.Logic.Examples.Cdna5.cfg := by decide

/-- The code object's segments alone. -/
def codeImage : LaunchImage := { segments := add3CodeSegs }

/-- The memory image of the launch. -/
def add3Image (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : LaunchImage :=
  imageOfBufs add3CodeSegs kernargAddr (kargBytes Ad Aa Ab Ac)
    (add3Buffers Ad Aa Ab Ac bd ba bb bc)

/-- The dispatch: placements, waves, error. It does not depend on the image (no kernarg
preload), so it is stated for the default image (`dispatch_indep`). -/
def add3Waves :
    Array WgPlacement × Array (WaveSlot × WaveState (add3Entry.config DeviceConfig.mi455x)) ×
      Option LaunchError :=
  dispatchWavesOn DeviceConfig.mi455x add3Entry default

theorem dispatch_indep (img : LaunchImage) :
    dispatchWavesOn DeviceConfig.mi455x add3Entry img = add3Waves := by
  unfold add3Waves
  kernel_rfl

theorem add3Waves_err : add3Waves.2.2 = none := by decide +kernel

theorem add3Waves_size : add3Waves.2.1.size = 1 := by decide +kernel

/-- The one wave's slot. -/
def add3Slot : WaveSlot := (add3Waves.2.1[0]'(by rw [add3Waves_size]; decide)).1

/-- The one wave. -/
def add3Wave : WaveState (add3Entry.config DeviceConfig.mi455x) :=
  (add3Waves.2.1[0]'(by rw [add3Waves_size]; decide)).2

theorem add3Waves_eq : add3Waves.2.1 = #[(add3Slot, add3Wave)] := by
  apply Array.ext
  · rw [add3Waves_size]; rfl
  · intro i h1 _
    have hi : i = 0 := by rw [add3Waves_size] at h1; omega
    subst hi
    rfl

/-- The `Loaded` record of the launch. -/
def add3Loaded (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : Loaded :=
  loadedOfBufs (add3Inputs Ad Aa Ab Ac bd ba bb bc) add3Cos add3Co add3CodeSegs
    (kargBytes Ad Aa Ab Ac) (add3Buffers Ad Aa Ab Ac bd ba bb bc)

/-- The launch. -/
def add3Launch (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : Launch :=
  { device := DeviceConfig.mi455x, loaded := add3Loaded Ad Aa Ab Ac bd ba bb bc,
    entry := add3Entry, config := add3Entry.config DeviceConfig.mi455x,
    valid := add3Config_valid, placements := add3Waves.1, waves := add3Waves.2.1,
    image := add3Image Ad Aa Ab Ac bd ba bb bc }

/-- The launch's configuration is `WaveConfig.gfx1250R` at `fillRegs` (128 SGPRs, 16 VGPRs). -/
theorem add3Launch_config_regs (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) :
    (add3Launch Ad Aa Ab Ac bd ba bb bc).config = @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs :=
  rfl

/-! ## The contract -/

/-- What the launch theorem assumes about one buffer `buf` at `A` (module docstring). -/
structure BufOk (A : Nat) (buf : ByteArray) : Prop where
  align : A % 4 = 0
  size : buf.size = 128
  fits : A + 128 ≤ 2 ^ 64
  code : A + 128 ≤ codeBase ∨ codeEnd ≤ A
  kernarg : A + 128 ≤ kernargAddr ∨ kernargAddr + 4096 ≤ A

/-- What the launch theorem assumes about the four pointers and buffers (module docstring):
each buffer is `BufOk`, and the four 128-byte ranges are pairwise disjoint. -/
structure Contract (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) : Prop where
  d : BufOk Ad bd
  a : BufOk Aa ba
  b : BufOk Ab bb
  c : BufOk Ac bc
  sep_da : Ad + 128 ≤ Aa ∨ Aa + 128 ≤ Ad
  sep_db : Ad + 128 ≤ Ab ∨ Ab + 128 ≤ Ad
  sep_dc : Ad + 128 ≤ Ac ∨ Ac + 128 ≤ Ad
  sep_ab : Aa + 128 ≤ Ab ∨ Ab + 128 ≤ Aa
  sep_ac : Aa + 128 ≤ Ac ∨ Ac + 128 ≤ Aa
  sep_bc : Ab + 128 ≤ Ac ∨ Ac + 128 ≤ Ab

/-! ## The image -/

theorem add3Image_eq (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) :
    add3Image Ad Aa Ab Ac bd ba bb bc =
      { segments :=
          ((((add3CodeSegs.push (kernargSeg kernargAddr (kargBytes Ad Aa Ab Ac))).push
            (bufferSegAt 0 Ad bd)).push (bufferSegAt 1 Aa ba)).push (bufferSegAt 2 Ab bb)).push
            (bufferSegAt 3 Ac bc) } :=
  imageOfBufs_four _ _ _ _ _ _ _ _ _ _ _

theorem not_covers_buf {k A x : Nat} {buf : ByteArray} (hs : buf.size = 128)
    (h : x < A ∨ A + 128 ≤ x) : ¬ Covers (bufferSegAt k A buf) x := by
  simp only [Covers, bufferSegAt, hs]
  omega

theorem covers_buf {k A x : Nat} {buf : ByteArray} (hs : buf.size = 128) (h1 : A ≤ x)
    (h2 : x < A + 128) : Covers (bufferSegAt k A buf) x := by
  simp only [Covers, bufferSegAt, hs]
  omega

theorem not_covers_kernarg {Ad Aa Ab Ac x : Nat}
    (h : x < kernargAddr ∨ kernargAddr + 32 ≤ x) :
    ¬ Covers (kernargSeg kernargAddr (kargBytes Ad Aa Ab Ac)) x := by
  simp only [Covers, kernargSeg, kargBytes_size]
  omega

theorem add3Image_byte_code {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) {x : Nat} (hx1 : codeBase ≤ x) (hx2 : x < codeEnd) :
    (add3Image Ad Aa Ab Ac bd ba bb bc).byte x = codeImage.byte x := by
  have hd := h.d.code
  have ha := h.a.code
  have hb := h.b.code
  have hc := h.c.code
  unfold codeBase codeEnd at *
  rw [add3Image_eq, byte_push_of_not_mem _ _ _ (not_covers_buf h.c.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.b.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.a.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.d.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_kernarg (by unfold kernargAddr; omega))]
  rfl

theorem add3Image_byte_kernarg {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) {i : Nat} (hi : i < 32) :
    (add3Image Ad Aa Ab Ac bd ba bb bc).byte (kernargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytes Ad Aa Ab Ac) i) := by
  have hd := h.d.kernarg
  have ha := h.a.kernarg
  have hb := h.b.kernarg
  have hc := h.c.kernarg
  unfold kernargAddr at *
  rw [add3Image_eq, byte_push_of_not_mem _ _ _ (not_covers_buf h.c.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.b.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.a.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.d.size (by omega)),
    byte_push_of_mem _ _ _ (by simp only [Covers, kernargSeg, kargBytes_size, kernargAddr]; omega)]
  simp [kernargSeg, kernargAddr]

theorem add3Image_byte_d {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) {i : Nat} (hi : i < 128) :
    (add3Image Ad Aa Ab Ac bd ba bb bc).byte (Ad + i) = BitVec.ofNat 8 (byteAt bd i) := by
  have h1 := h.sep_dc
  have h2 := h.sep_db
  have h3 := h.sep_da
  rw [add3Image_eq, byte_push_of_not_mem _ _ _ (not_covers_buf h.c.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.b.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.a.size (by omega)),
    byte_push_of_mem _ _ _ (covers_buf h.d.size (by omega) (by omega))]
  simp [bufferSegAt]

theorem add3Image_byte_a {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) {i : Nat} (hi : i < 128) :
    (add3Image Ad Aa Ab Ac bd ba bb bc).byte (Aa + i) = BitVec.ofNat 8 (byteAt ba i) := by
  have h1 := h.sep_ac
  have h2 := h.sep_ab
  rw [add3Image_eq, byte_push_of_not_mem _ _ _ (not_covers_buf h.c.size (by omega)),
    byte_push_of_not_mem _ _ _ (not_covers_buf h.b.size (by omega)),
    byte_push_of_mem _ _ _ (covers_buf h.a.size (by omega) (by omega))]
  simp [bufferSegAt]

theorem add3Image_byte_b {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) {i : Nat} (hi : i < 128) :
    (add3Image Ad Aa Ab Ac bd ba bb bc).byte (Ab + i) = BitVec.ofNat 8 (byteAt bb i) := by
  have h1 := h.sep_bc
  rw [add3Image_eq, byte_push_of_not_mem _ _ _ (not_covers_buf h.c.size (by omega)),
    byte_push_of_mem _ _ _ (covers_buf h.b.size (by omega) (by omega))]
  simp [bufferSegAt]

theorem add3Image_byte_c {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) {i : Nat} (hi : i < 128) :
    (add3Image Ad Aa Ab Ac bd ba bb bc).byte (Ac + i) = BitVec.ofNat 8 (byteAt bc i) := by
  rw [add3Image_eq, byte_push_of_mem _ _ _ (covers_buf h.c.size (by omega) (by omega))]
  simp [bufferSegAt]

theorem add3Image_codePages (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) :
    (add3Image Ad Aa Ab Ac bd ba bb bc).codePages = [0x11000] := by
  rw [add3Image_eq, codePages_push_noncode _ _ rfl, codePages_push_noncode _ _ rfl,
    codePages_push_noncode _ _ rfl, codePages_push_noncode _ _ rfl,
    codePages_push_noncode _ _ rfl]
  decide +kernel

/-! ## `loadLaunch` and `launch` -/

theorem add3_check (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) :
    (add3Inputs Ad Aa Ab Ac bd ba bb bc).check = .ok () := by
  kernel_rfl

/-- Byte `off` of the code object file. -/
def objByte (off : Nat) : BitVec 8 := BitVec.ofNat 8 (byteAt add3Object off)

theorem codeImage_eq : codeImage = { segments := (#[codeSeg0].push codeSeg1).push codeSeg2 } :=
  rfl

theorem codeSeg0_size : codeSeg0.bytes.size = 0x600 :=
  slice_size (by rw [add3Object_size]; decide)

theorem codeSeg1_size : codeSeg1.bytes.size = 0x200 :=
  slice_size (by rw [add3Object_size]; decide)

theorem codeSeg2_size : codeSeg2.bytes.size = 0x70 :=
  slice_size (by rw [add3Object_size]; decide)

/-- PT_LOAD 0 maps file offset `a - 0x10000` at `a`. -/
theorem codeImage_byte0 {a : Nat} (h1 : 0x10000 ≤ a) (h2 : a < 0x10600) :
    codeImage.byte a = objByte (a - 0x10000) := by
  have n2 : ¬ Covers codeSeg2 a := by
    unfold Covers; rw [codeSeg2_size]; show ¬ (0x12800 ≤ a ∧ _); omega
  have n1 : ¬ Covers codeSeg1 a := by
    unfold Covers; rw [codeSeg1_size]; show ¬ (0x11600 ≤ a ∧ _); omega
  have m0 : Covers codeSeg0 a := by
    unfold Covers; rw [codeSeg0_size]; exact ⟨h1, h2⟩
  rw [codeImage_eq, byte_push_of_not_mem _ _ _ n2, byte_push_of_not_mem _ _ _ n1,
    show (#[codeSeg0] : Array Segment) = (#[] : Array Segment).push codeSeg0 from rfl,
    byte_push_of_mem _ _ _ m0]
  show BitVec.ofNat 8 (byteAt (RjIsa.Launch.slice add3Object 0 0x600) (a - 0x10000)) =
    BitVec.ofNat 8 (byteAt add3Object (a - 0x10000))
  rw [byteAt_slice (by omega) (by rw [add3Object_size]; omega), Nat.zero_add]

/-- PT_LOAD 1 maps file offset `a - 0x11000` at `a`. -/
theorem codeImage_byte1 {a : Nat} (h1 : 0x11600 ≤ a) (h2 : a < 0x11800) :
    codeImage.byte a = objByte (a - 0x11000) := by
  have n2 : ¬ Covers codeSeg2 a := by
    unfold Covers; rw [codeSeg2_size]; show ¬ (0x12800 ≤ a ∧ _); omega
  have m1 : Covers codeSeg1 a := by
    unfold Covers; rw [codeSeg1_size]; exact ⟨h1, h2⟩
  rw [codeImage_eq, byte_push_of_not_mem _ _ _ n2, byte_push_of_mem _ _ _ m1]
  show BitVec.ofNat 8 (byteAt (RjIsa.Launch.slice add3Object 0x600 0x200) (a - 0x11600)) =
    BitVec.ofNat 8 (byteAt add3Object (a - 0x11000))
  rw [byteAt_slice (by omega) (by rw [add3Object_size]; omega),
    show 0x600 + (a - 0x11600) = a - 0x11000 by omega]

/-- The descriptor bytes, from the file. -/
def kdFileBytes : ByteArray := ⟨(Array.range 64).map fun i => (objByte (0x5C0 + i)).toNat.toUInt8⟩

theorem kdFile_decode : KernelDescriptor.decode kdFileBytes = add3Kd := by decide +kernel

theorem codeImage_read_kd : codeImage.read kernelObject 64 = kdFileBytes := by
  unfold LaunchImage.read kdFileBytes
  apply congrArg ByteArray.mk
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Array.getElem_range, Array.size_map, Array.size_range] at h1 ⊢
  rw [codeImage_byte0 (by unfold kernelObject; omega) (by unfold kernelObject; omega),
    show kernelObject + i - 0x10000 = 0x5C0 + i by unfold kernelObject; omega]

theorem codeImage_kd : KernelDescriptor.decode (codeImage.read kernelObject 64) = add3Kd := by
  rw [codeImage_read_kd, kdFile_decode]

theorem add3_loadLaunch {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) :
    loadLaunch (add3Inputs Ad Aa Ab Ac bd ba bb bc) = .ok (add3Loaded Ad Aa Ab Ac bd ba bb bc) := by
  obtain ⟨hp, hco, hkd, hload, halign, _⟩ := parse_facts
  refine loadLaunch_raw (add3Inputs Ad Aa Ab Ac bd ba bb bc) (add3_check Ad Aa Ab Ac bd ba bb bc)
    rfl hp hco ?_ hload rfl (by rw [kargBytes_size]; decide) ?_ rfl ?_ rfl
  · show add3Co.kdOffset "add3_i32" ≠ 0
    rw [hkd]; decide
  · show kernargAddr % kernargAlign (entryOf add3Co "add3_i32") = 0
    rw [halign]; decide
  · intro p hp
    simp only [add3Buffers, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [h.d.size]; decide
    · rw [h.a.size]; decide
    · rw [h.b.size]; decide
    · rw [h.c.size]; decide

theorem add3_loaded_kd {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) : (add3Loaded Ad Aa Ab Ac bd ba bb bc).kd = add3Kd := by
  obtain ⟨_, _, hkd, _⟩ := parse_facts
  show KernelDescriptor.decode ((add3Image Ad Aa Ab Ac bd ba bb bc).read
    ((codeBase + add3Co.kdOffset "add3_i32") % 2 ^ 64) 64) = add3Kd
  rw [hkd]
  rw [show (codeBase + kdOff) % 2 ^ 64 = kernelObject by decide]
  rw [← codeImage_kd]
  congr 1
  apply read_congr
  intro i hi
  exact add3Image_byte_code h (by unfold kernelObject codeBase; omega)
    (by unfold kernelObject codeEnd; omega)

theorem add3_loaded_packet (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) :
    (add3Loaded Ad Aa Ab Ac bd ba bb bc).packet = add3Packet := by
  obtain ⟨_, _, hkd, _⟩ := parse_facts
  show { setup := 1, workgroupSize := ⟨32, 1, 1⟩, gridSize := ⟨32, 1, 1⟩,
         privateSegmentSize := 0, groupSegmentSize := 0,
         kernelObject := (codeBase + add3Co.kdOffset "add3_i32") % 2 ^ 64,
         kernargAddress := kernargAddr } = add3Packet
  rw [hkd]
  rfl

theorem add3_admit : admitGfx1250 DeviceConfig.mi455x add3Packet add3Kd = .ok add3Entry := by
  kernel_rfl

/-- The launch theorem: `launch` succeeds with `add3Launch`. -/
theorem add3_launch_ok {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) :
    launch (add3Inputs Ad Aa Ab Ac bd ba bb bc) = .ok (add3Launch Ad Aa Ab Ac bd ba bb bc) := by
  have hl := add3_loadLaunch h
  have he : admitGfx1250 (add3Inputs Ad Aa Ab Ac bd ba bb bc).device
      (add3Loaded Ad Aa Ab Ac bd ba bb bc).packet (add3Loaded Ad Aa Ab Ac bd ba bb bc).kd =
        .ok add3Entry := by
    rw [add3_loaded_packet, add3_loaded_kd h]
    exact add3_admit
  have hd : (dispatchWavesOn (add3Inputs Ad Aa Ab Ac bd ba bb bc).device add3Entry
      (add3Loaded Ad Aa Ab Ac bd ba bb bc).image).2.2 = none := by
    rw [show (add3Inputs Ad Aa Ab Ac bd ba bb bc).device = DeviceConfig.mi455x from rfl,
      dispatch_indep]
    exact add3Waves_err
  rw [launch_of_loaded (add3Inputs Ad Aa Ab Ac bd ba bb bc) hl rfl he rfl add3Config_valid hd]
  have e1 : ∀ img, dispatchWavesOn (add3Inputs Ad Aa Ab Ac bd ba bb bc).device add3Entry img =
      add3Waves := dispatch_indep
  rw [e1]
  rfl

/-! ## The wave -/

theorem add3Wave_pc : add3Wave.pc = 0x11600#64 := by decide +kernel

/-- The entry PC is the code base plus the ELF address of `add3_i32` (`entryVaddr`). -/
theorem add3Wave_pc_entry : add3Wave.pc = BitVec.ofNat 64 (codeBase + entryVaddr) := by
  rw [add3Wave_pc]; decide

theorem add3Wave_s0 : add3Wave.readCell (.sgpr 0) = BitVec.ofNat 32 kernargAddr := by
  decide +kernel

theorem add3Wave_s1 : add3Wave.readCell (.sgpr 1) = 0 := by decide +kernel

theorem add3Wave_v0_all :
    ((List.range 32).all fun l => add3Wave.readCell (.vgpr 0 l) == BitVec.ofNat 32 l) = true := by
  decide +kernel

theorem add3Wave_v0 {l : Nat} (hl : l < 32) :
    add3Wave.readCell (.vgpr 0 l) = BitVec.ofNat 32 l := by
  have h := List.all_eq_true.mp add3Wave_v0_all l (List.mem_range.mpr hl)
  simpa using h

theorem add3Wave_exec : add3Wave.exec = 0xFFFFFFFF#64 := by decide +kernel

theorem add3Wave_execMask :
    (RjIsa.Operand.execMaskP (add3Entry.config DeviceConfig.mi455x)).run
      (RjIsa.Operand.readLoc add3Wave) = 0xFFFFFFFF#64 := by
  decide +kernel

theorem add3Wave_mode : add3Wave.mode = 0xF0#32 := by decide +kernel

theorem add3Wave_wait : add3Wave.wait = {} := by decide +kernel

theorem add3Wave_sleep : add3Wave.sleep.cycles = 0 := by decide +kernel

theorem add3Wave_writeMask : add3Wave.vgprWriteMaskView = 0xFFFFFFFF#64 := by decide +kernel

theorem add3Wave_ready : ReadyOn add3Wave := by
  refine ⟨by decide +kernel, by decide +kernel, fun l hl => ?_, by decide +kernel⟩
  rw [add3Wave_execMask] at hl
  rw [add3Wave_writeMask]
  exact hl

/-! ## The machine state -/

/-- The single-wave gfx1250 machine at the first instruction. -/
def add3State (Ad Aa Ab Ac : Nat) (bd ba bb bc : ByteArray) :
    Isa.cdna5.State (add3Launch Ad Aa Ab Ac bd ba bb bc).config :=
  { slot := { wave := add3Wave }, cu := { mem := (add3Launch Ad Aa Ab Ac bd ba bb bc).memSys } }

section
variable {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}

theorem add3State_vm :
    (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm =
      { layout := (add3Image Ad Aa Ab Ac bd ba bb bc).legacyLayout,
        mem := (add3Image Ad Aa Ab Ac bd ba bb bc).backing } :=
  rfl

theorem add3State_get (x : Nat) :
    (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.get x =
      (add3Image Ad Aa Ab Ac bd ba bb bc).byte x := by
  rw [add3State_vm]
  simp [Backing.get, LaunchImage.backing]

theorem add3State_idle : RjIsa.Logic.Cdna5.Idle (add3State Ad Aa Ab Ac bd ba bb bc) :=
  ⟨rfl, add3Wave_sleep, add3Wave_ready.pend⟩

theorem add3State_scripted : Scripted (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm :=
  fun _ => rfl

/-- The text words, from the file (`add3_i32` at file offset `0x600`). -/
theorem file_words :
    ((List.range textCode.size).all fun k =>
      BitVec.ofNat 32 (leValue ((Array.range 4).map fun i => objByte (0x600 + 4 * k + i))) ==
        textCode[k]!) = true := by
  decide +kernel

theorem add3State_loaded (h : Contract Ad Aa Ab Ac bd ba bb bc) :
    RjIsa.Logic.Cdna5.Loaded 0x11600#64 textCode (add3State Ad Aa Ab Ac bd ba bb bc) := by
  have hsz : textCode.size = 27 := rfl
  refine ⟨by rw [hsz]; decide, fun k hk => ?_, ?_⟩
  · have hw := List.all_eq_true.mp file_words k (List.mem_range.mpr hk)
    simp only [beq_iff_eq] at hw
    rw [getElem!_pos textCode k hk] at hw
    rw [← hw]
    have hg : (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.getN (0x11600 + 4 * k) 4 =
        (Array.range 4).map fun i => objByte (0x600 + 4 * k + i) := by
      unfold Backing.getN
      apply Array.ext (by simp)
      intro j hj _
      simp only [Array.getElem_map, Array.getElem_range, Array.size_map, Array.size_range] at hj ⊢
      rw [add3State_get, add3Image_byte_code h (by unfold codeBase; omega)
        (by unfold codeEnd; omega), codeImage_byte1 (by omega) (by omega),
        show 0x11600 + 4 * k + j - 0x11000 = 0x600 + 4 * k + j by omega]
    show BitVec.ofNat 32
      (leValue ((add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.getN (0x11600 + 4 * k) 4)) = _
    rw [hg]
  · refine ⟨show 0 < 4096 by decide, fun x hx1 hx2 => ?_⟩
    have hb : (0x11600#64).toNat = 0x11600 := rfl
    simp only [RjIsa.Logic.MachineLift.lineOf, hsz, hb] at hx1 hx2
    have hx : x < 2 ^ 64 := by omega
    refine ⟨⟨_, legacyLayout_runOf? (add3Image Ad Aa Ab Ac bd ba bb bc) hx, rfl⟩, ?_⟩
    show (add3Image Ad Aa Ab Ac bd ba bb bc).legacyLayout.isCode x = true
    rw [legacyLayout_isCode, add3Image_codePages]
    have : x - x % 4096 = 0x11000 := by omega
    rw [this]
    decide

/-! ## Memory bytes and access facts -/

theorem add3State_kernarg (h : Contract Ad Aa Ab Ac bd ba bb bc) {i : Nat} (hi : i < 32) :
    (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem.get (kernargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytes Ad Aa Ab Ac) i) := by
  rw [add3State_get, add3Image_byte_kernarg h hi]

theorem ofNat8_mod (x : Nat) : BitVec.ofNat 8 (x % 256) = BitVec.ofNat 8 x := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- The kernarg segment holds `Ad`, `Aa`, `Ab`, `Ac` at offsets 0, 8, 16, 24, little-endian. -/
theorem add3State_kernarg_ptrs (h : Contract Ad Aa Ab Ac bd ba bb bc) {i : Nat} (hi : i < 8) :
    let m := (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem
    m.get (kernargAddr + i) = BitVec.ofNat 8 (Ad >>> (8 * i)) ∧
    m.get (kernargAddr + (8 + i)) = BitVec.ofNat 8 (Aa >>> (8 * i)) ∧
    m.get (kernargAddr + (16 + i)) = BitVec.ofNat 8 (Ab >>> (8 * i)) ∧
    m.get (kernargAddr + (24 + i)) = BitVec.ofNat 8 (Ac >>> (8 * i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add3State_kernarg h (by omega), byteAt_kargBytes_d Ad Aa Ab Ac hi, ofNat8_mod]
  · rw [add3State_kernarg h (by omega), byteAt_kargBytes_a Ad Aa Ab Ac hi, ofNat8_mod]
  · rw [add3State_kernarg h (by omega), byteAt_kargBytes_b Ad Aa Ab Ac hi, ofNat8_mod]
  · rw [add3State_kernarg h (by omega), byteAt_kargBytes_c Ad Aa Ab Ac hi, ofNat8_mod]

/-- Byte `i` of each buffer. -/
theorem add3State_bufs (h : Contract Ad Aa Ab Ac bd ba bb bc) {i : Nat} (hi : i < 128) :
    let m := (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.mem
    m.get (Ad + i) = BitVec.ofNat 8 (byteAt bd i) ∧
    m.get (Aa + i) = BitVec.ofNat 8 (byteAt ba i) ∧
    m.get (Ab + i) = BitVec.ofNat 8 (byteAt bb i) ∧
    m.get (Ac + i) = BitVec.ofNat 8 (byteAt bc i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [add3State_get, add3Image_byte_d h hi]
  · rw [add3State_get, add3Image_byte_a h hi]
  · rw [add3State_get, add3Image_byte_b h hi]
  · rw [add3State_get, add3Image_byte_c h hi]

theorem add3State_kernarg_read {i : Nat} (hi : i < 32) :
    DataOk (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.layout .read (kernargAddr + i) := by
  rw [add3State_vm]
  refine dataOk_legacy _ (by decide) (by unfold kernargAddr; omega) ?_
  rw [add3Image_codePages]
  have : (kernargAddr + i) - (kernargAddr + i) % 4096 = 0x400000 := by unfold kernargAddr; omega
  rw [this]
  decide

/-- A byte of a `BufOk` buffer is `DataOk` for every access kind but `execute`. -/
theorem add3State_buf_access {A : Nat} {buf : ByteArray} (hA : BufOk A buf) {k : AccessKind}
    (hk : k ≠ .execute) {i : Nat} (hi : i < 128) :
    DataOk (add3State Ad Aa Ab Ac bd ba bb bc).cu.mem.vm.layout k (A + i) := by
  have hc := hA.code
  have hf := hA.fits
  rw [add3State_vm]
  refine dataOk_legacy _ hk (by omega) ?_
  rw [add3Image_codePages]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
  intro he
  unfold codeBase codeEnd at hc
  omega

end

/-! ## The launch theorem -/

/-- The launch theorem: for all `Ad Aa Ab Ac` and `bd ba bb bc` under `Contract`, the launch
succeeds with one wave at the entry PC, and the machine state at the first instruction has the
facts the region proofs assume (module docstring): the wave's registers, `Idle`, `Loaded` of
`textCode`, `Scripted`, the kernarg bytes (raw and as the four pointers), the bytes of each
buffer, read access to the 32 kernarg bytes and to `a`, `b`, `c`, write access to `d`. -/
theorem add3_launch {Ad Aa Ab Ac : Nat} {bd ba bb bc : ByteArray}
    (h : Contract Ad Aa Ab Ac bd ba bb bc) :
    let L := add3Launch Ad Aa Ab Ac bd ba bb bc
    let s0 := add3Wave
    let st0 := add3State Ad Aa Ab Ac bd ba bb bc
    launch (add3Inputs Ad Aa Ab Ac bd ba bb bc) = .ok L ∧
    L.config = add3Config ∧ L.config ≠ RjIsa.Logic.Examples.Cdna5.cfg ∧
    L.waves = #[(add3Slot, s0)] ∧
    s0.pc = BitVec.ofNat 64 (codeBase + entryVaddr) ∧
    s0.readCell (.sgpr 0) = BitVec.ofNat 32 kernargAddr ∧ s0.readCell (.sgpr 1) = 0 ∧
    (∀ l, l < 32 → s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) ∧
    s0.exec = 0xFFFFFFFF#64 ∧ s0.mode = 0xF0#32 ∧ s0.wait = {} ∧ ReadyOn s0 ∧
    st0 = { slot := { wave := s0 }, cu := { mem := L.memSys } } ∧
    RjIsa.Logic.Cdna5.Idle st0 ∧
    RjIsa.Logic.Cdna5.Loaded (BitVec.ofNat 64 (codeBase + entryVaddr)) textCode st0 ∧
    Scripted st0.cu.mem.vm ∧
    (∀ i, i < 32 → st0.cu.mem.vm.mem.get (kernargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytes Ad Aa Ab Ac) i)) ∧
    (∀ i, i < 8 →
      st0.cu.mem.vm.mem.get (kernargAddr + i) = BitVec.ofNat 8 (Ad >>> (8 * i)) ∧
      st0.cu.mem.vm.mem.get (kernargAddr + (8 + i)) = BitVec.ofNat 8 (Aa >>> (8 * i)) ∧
      st0.cu.mem.vm.mem.get (kernargAddr + (16 + i)) = BitVec.ofNat 8 (Ab >>> (8 * i)) ∧
      st0.cu.mem.vm.mem.get (kernargAddr + (24 + i)) = BitVec.ofNat 8 (Ac >>> (8 * i))) ∧
    (∀ i, i < 128 →
      st0.cu.mem.vm.mem.get (Ad + i) = BitVec.ofNat 8 (byteAt bd i) ∧
      st0.cu.mem.vm.mem.get (Aa + i) = BitVec.ofNat 8 (byteAt ba i) ∧
      st0.cu.mem.vm.mem.get (Ab + i) = BitVec.ofNat 8 (byteAt bb i) ∧
      st0.cu.mem.vm.mem.get (Ac + i) = BitVec.ofNat 8 (byteAt bc i)) ∧
    (∀ i, i < 32 → DataOk st0.cu.mem.vm.layout .read (kernargAddr + i)) ∧
    (∀ i, i < 128 → DataOk st0.cu.mem.vm.layout .write (Ad + i)) ∧
    (∀ i, i < 128 →
      DataOk st0.cu.mem.vm.layout .read (Aa + i) ∧
      DataOk st0.cu.mem.vm.layout .read (Ab + i) ∧
      DataOk st0.cu.mem.vm.layout .read (Ac + i)) := by
  have hc : (add3Launch Ad Aa Ab Ac bd ba bb bc).config = add3Config := add3Entry_config
  exact ⟨add3_launch_ok h, hc, hc ▸ add3Config_ne_cfg, add3Waves_eq,
    add3Wave_pc_entry, add3Wave_s0, add3Wave_s1, fun l hl => add3Wave_v0 hl, add3Wave_exec,
    add3Wave_mode, add3Wave_wait, add3Wave_ready, rfl, add3State_idle,
    add3State_loaded h, add3State_scripted, fun i hi => add3State_kernarg h hi,
    fun i hi => add3State_kernarg_ptrs h hi, fun i hi => add3State_bufs h hi,
    fun i hi => add3State_kernarg_read hi,
    fun i hi => add3State_buf_access h.d (by decide) hi,
    fun i hi => ⟨add3State_buf_access h.a (by decide) hi, add3State_buf_access h.b (by decide) hi,
      add3State_buf_access h.c (by decide) hi⟩⟩

end RjLLVM.Add3Kernel
