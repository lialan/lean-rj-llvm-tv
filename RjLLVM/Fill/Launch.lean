-- SPDX-License-Identifier: MIT
import RjLLVM.Fill.Code
import RjLLVM.Fill.Parse
import RjIsa.Machine.Cdna5.Isa
import RjIsa.Logic.Cdna5.MachineLift
import RjIsa.Logic.Examples.Cdna5.Common

/-!
# `fill_i32`: the launch theorem

For every output address `A`, value `value` and output buffer `buf` that meet `Contract`,
`launch (fillInputs A value buf)` succeeds with `fillLaunch A value buf` (`fill_launch_ok`): one
wave `fillWave` at the entry PC `0x11500`, with `s[0:1]` the kernarg address, `v0` lane `l` equal
to `l`, EXEC all 32 lanes, MODE `0xF0` and the wait counters 0; its memory holds the kernarg
bytes at `0x400000`, `buf` at `A` and the text of `fill_i32` (`textCode`) at the entry PC on a
code page. `fill_launch` collects the facts the later proofs need.

## The contract

* `A % 4 = 0`, `buf.size = 128` (32 lanes of 4 bytes), `A + 128 ≤ 2^64`;
* `[A, A + 128)` does not meet the code object's pages `[0x10000, 0x13000)` (`codeBase` to
  `codeEnd`: the three PT_LOADs, the descriptor at `0x104C0` and the text page `0x11000`);
* `[A, A + 128)` does not meet the kernarg page `[0x400000, 0x401000)`.

The image has no other segment: the descriptor asks for no private segment
(`fillEntry.privateSegmentFixedSize = 0`), so `Loaded.admit` adds no scratch pool segment, and
the launch maps no other range. The flat apertures of `DeviceConfig.mi455x` (LDS at `2^48`,
private at `2^49`) are not part of the image; `global_*` instructions do not use them.

## The wave configuration

The launch's wave configuration is `fillConfig`: wave32 gfx1250 with 128 SGPRs and 16 VGPRs
(the descriptor's VGPR granule) and the CU's 128-word SGPR block (`sgprsPerWf := some 128`). It
is not `RjIsa.Logic.Examples.Cdna5.cfg` (`WaveConfig.gfx1250Full`: 106 SGPRs, 1024 VGPRs,
`sgprsPerWf := none`; `fillConfig_ne_cfg`). The wave is a `WaveState` of the launch's
configuration, so `Ready`, `MInv` and the MemLift theorems (stated for `cfg`) do not apply to it
as they are; `fill_launch` gives the four fields of `Ready` for the launch's configuration instead
(`ReadyOn`).
-/

namespace RjLLVM.Fill

open RjIsa RjIsa.Launch RjIsa.Mem RjIsa.Machine RjIsa.Logic.Cdna5.Lift
open RjIsa.Verify.MachineMem (Scripted DataOk)

set_option maxRecDepth 100000

/-! ## Constants of the launch -/

/-- The end of the code object's mapped range: PT_LOAD 2 ends at `0x12700 + 0x900`. -/
def codeEnd : Nat := 0x13000

/-- The kernel descriptor at `0x104C0`. -/
def fillKd : KernelDescriptor :=
  { groupSegmentFixedSize := 0, privateSegmentFixedSize := 0, kernargSize := 12,
    entryOffset := 0x1040#64, rsrc3 := 16, rsrc1 := 3222208512, rsrc2 := 132,
    codeProperties := 1032, kernargPreload := 0 }

/-- The address of the kernel descriptor (`kernel_object` of the packet). -/
def kernelObject : Nat := 0x104C0

/-- The AQL packet. -/
def fillPacket : AqlPacket :=
  { setup := 1, workgroupSize := ⟨32, 1, 1⟩, gridSize := ⟨32, 1, 1⟩, privateSegmentSize := 0,
    groupSegmentSize := 0, kernelObject := kernelObject, kernargAddress := kernargAddr }

/-- The admitted dispatch. -/
def fillEntry : DispatchEntry :=
  { dispatchId := 1, kernelObject := kernelObject, kd := fillKd, entryPc := 0x11500#64,
    waveSize := 32, wfsPerWg := 1, totalWgs := 1, gridSize := ⟨32, 1, 1⟩,
    gridWgs := ⟨1, 1, 1⟩, workgroupSize := ⟨32, 1, 1⟩, sgprsPerWf := 128, vgprsPerWf := 16,
    accumVgprBase := 0, numUserSgprs := 2, kernargAddr := kernargAddr, kernargSize := 12,
    privateSegmentFixedSize := 0, groupSegmentFixedSize := 0, initialMode := 0xf0#32,
    scratchBacking := 0, queuePacketId := 0, queueId := 1, processId := 0,
    clusterSize := ⟨1, 1, 1⟩, clusterCount := ⟨1, 1, 1⟩, gridYzValid := false,
    namedBarriers := 0, scratchWaveLimitPerSe := none }

/-- The wave configuration of the launch. -/
def fillConfig : WaveConfig :=
  { arch := .gfx1250, waveSize := .w32, numSgprs := 128, numVgprs := 16, accumOffset := 0,
    semantics := .compatibility, hostFlags := 0, sgprsPerWf := some 128 }

theorem fillEntry_config : fillEntry.config DeviceConfig.mi455x = fillConfig := by decide

theorem fillConfig_valid : (fillEntry.config DeviceConfig.mi455x).Valid := by decide

/-- The launch's configuration is not the one of the MemLift theorems. -/
theorem fillConfig_ne_cfg : fillConfig ≠ RjIsa.Logic.Examples.Cdna5.cfg := by decide

/-- The code object's segments alone. -/
def codeImage : LaunchImage := { segments := fillCodeSegs }

/-- The memory image of the launch. -/
def fillImage (A : Nat) (value : BitVec 32) (buf : ByteArray) : LaunchImage :=
  imageOf fillCodeSegs kernargAddr (kargBytes A value) A buf

/-- The dispatch: placements, waves, error. It does not depend on the image (no kernarg
preload), so it is stated for the default image (`dispatch_indep`). -/
def fillWaves :
    Array WgPlacement × Array (WaveSlot × WaveState (fillEntry.config DeviceConfig.mi455x)) ×
      Option LaunchError :=
  dispatchWavesOn DeviceConfig.mi455x fillEntry default

theorem dispatch_indep (img : LaunchImage) :
    dispatchWavesOn DeviceConfig.mi455x fillEntry img = fillWaves := by
  unfold fillWaves
  kernel_rfl

theorem fillWaves_err : fillWaves.2.2 = none := by decide +kernel

theorem fillWaves_size : fillWaves.2.1.size = 1 := by decide +kernel

/-- The one wave's slot. -/
def fillSlot : WaveSlot := (fillWaves.2.1[0]'(by rw [fillWaves_size]; decide)).1

/-- The one wave. -/
def fillWave : WaveState (fillEntry.config DeviceConfig.mi455x) :=
  (fillWaves.2.1[0]'(by rw [fillWaves_size]; decide)).2

theorem fillWaves_eq : fillWaves.2.1 = #[(fillSlot, fillWave)] := by
  apply Array.ext
  · rw [fillWaves_size]; rfl
  · intro i h1 _
    have hi : i = 0 := by rw [fillWaves_size] at h1; omega
    subst hi
    rfl

/-- The launch. -/
def fillLaunch (A : Nat) (value : BitVec 32) (buf : ByteArray) : Launch :=
  { device := DeviceConfig.mi455x,
    loaded := loadedOf (fillInputs A value buf) fillCos fillCo fillCodeSegs (kargBytes A value) A
      buf,
    entry := fillEntry, config := fillEntry.config DeviceConfig.mi455x, valid := fillConfig_valid,
    placements := fillWaves.1, waves := fillWaves.2.1, image := fillImage A value buf }

/-! ## The contract -/

/-- What the launch theorem assumes about the output pointer and buffer (module docstring). -/
structure Contract (A : Nat) (buf : ByteArray) : Prop where
  align : A % 4 = 0
  size : buf.size = 128
  fits : A + 128 ≤ 2 ^ 64
  code : A + 128 ≤ codeBase ∨ codeEnd ≤ A
  kernarg : A + 128 ≤ kernargAddr ∨ kernargAddr + 4096 ≤ A

/-! ## The image -/

theorem fillImage_byte_code {A : Nat} {value : BitVec 32} {buf : ByteArray}
    (h : Contract A buf) {a : Nat} (ha1 : codeBase ≤ a) (ha2 : a < codeEnd) :
    (fillImage A value buf).byte a = codeImage.byte a := by
  have hc := h.code
  have hs := h.size
  unfold fillImage imageOf
  rw [byte_push_of_not_mem _ _ _ (by simp only [Covers, bufferSeg, hs]; unfold codeBase codeEnd at *; omega),
    byte_push_of_not_mem _ _ _ (by simp only [Covers, kernargSeg, kargBytes_size]; unfold codeBase codeEnd kernargAddr at *; omega)]
  rfl

theorem fillImage_byte_kernarg {A : Nat} {value : BitVec 32} {buf : ByteArray}
    (h : Contract A buf) {i : Nat} (hi : i < 12) :
    (fillImage A value buf).byte (kernargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytes A value) i) := by
  have hk := h.kernarg
  have hs := h.size
  unfold fillImage imageOf
  rw [byte_push_of_not_mem _ _ _ (by simp only [Covers, bufferSeg, hs]; unfold kernargAddr at *; omega),
    byte_push_of_mem _ _ _ (by simp only [Covers, kernargSeg, kargBytes_size]; omega)]
  simp [kernargSeg]

theorem fillImage_byte_buf {A : Nat} {value : BitVec 32} {buf : ByteArray}
    (h : Contract A buf) {i : Nat} (hi : i < 128) :
    (fillImage A value buf).byte (A + i) = BitVec.ofNat 8 (byteAt buf i) := by
  have hs := h.size
  unfold fillImage imageOf
  rw [byte_push_of_mem _ _ _ (by simp only [Covers, bufferSeg, hs]; omega)]
  simp [bufferSeg]

theorem fillImage_codePages (A : Nat) (value : BitVec 32) (buf : ByteArray) :
    (fillImage A value buf).codePages = [0x11000] := by
  unfold fillImage imageOf
  rw [codePages_push_noncode _ _ rfl, codePages_push_noncode _ _ rfl]
  decide +kernel

/-! ## `loadLaunch` and `launch` -/

theorem fill_check (A : Nat) (value : BitVec 32) (buf : ByteArray) :
    (fillInputs A value buf).check = .ok () := by
  kernel_rfl

/-- Byte `off` of the code object file. -/
def objByte (off : Nat) : BitVec 8 := BitVec.ofNat 8 (byteAt fillObject off)

theorem codeImage_eq : codeImage = { segments := (#[codeSeg0].push codeSeg1).push codeSeg2 } := rfl

theorem codeSeg0_size : codeSeg0.bytes.size = 0x500 :=
  slice_size (by rw [fillObject_size]; decide)

theorem codeSeg1_size : codeSeg1.bytes.size = 0x200 :=
  slice_size (by rw [fillObject_size]; decide)

theorem codeSeg2_size : codeSeg2.bytes.size = 0x70 :=
  slice_size (by rw [fillObject_size]; decide)

/-- PT_LOAD 0 maps file offset `a - 0x10000` at `a`. -/
theorem codeImage_byte0 {a : Nat} (h1 : 0x10000 ≤ a) (h2 : a < 0x10500) :
    codeImage.byte a = objByte (a - 0x10000) := by
  have n2 : ¬ Covers codeSeg2 a := by
    unfold Covers; rw [codeSeg2_size]; show ¬ (0x12700 ≤ a ∧ _); omega
  have n1 : ¬ Covers codeSeg1 a := by
    unfold Covers; rw [codeSeg1_size]; show ¬ (0x11500 ≤ a ∧ _); omega
  have m0 : Covers codeSeg0 a := by
    unfold Covers; rw [codeSeg0_size]; exact ⟨h1, h2⟩
  rw [codeImage_eq, byte_push_of_not_mem _ _ _ n2, byte_push_of_not_mem _ _ _ n1,
    show (#[codeSeg0] : Array Segment) = (#[] : Array Segment).push codeSeg0 from rfl,
    byte_push_of_mem _ _ _ m0]
  show BitVec.ofNat 8 (byteAt (RjIsa.Launch.slice fillObject 0 0x500) (a - 0x10000)) =
    BitVec.ofNat 8 (byteAt fillObject (a - 0x10000))
  rw [byteAt_slice (by omega) (by rw [fillObject_size]; omega), Nat.zero_add]

/-- PT_LOAD 1 maps file offset `a - 0x11000` at `a`. -/
theorem codeImage_byte1 {a : Nat} (h1 : 0x11500 ≤ a) (h2 : a < 0x11700) :
    codeImage.byte a = objByte (a - 0x11000) := by
  have n2 : ¬ Covers codeSeg2 a := by
    unfold Covers; rw [codeSeg2_size]; show ¬ (0x12700 ≤ a ∧ _); omega
  have m1 : Covers codeSeg1 a := by
    unfold Covers; rw [codeSeg1_size]; exact ⟨h1, h2⟩
  rw [codeImage_eq, byte_push_of_not_mem _ _ _ n2, byte_push_of_mem _ _ _ m1]
  show BitVec.ofNat 8 (byteAt (RjIsa.Launch.slice fillObject 0x500 0x200) (a - 0x11500)) =
    BitVec.ofNat 8 (byteAt fillObject (a - 0x11000))
  rw [byteAt_slice (by omega) (by rw [fillObject_size]; omega),
    show 0x500 + (a - 0x11500) = a - 0x11000 by omega]

/-- The descriptor bytes, from the file. -/
def kdFileBytes : ByteArray := ⟨(Array.range 64).map fun i => (objByte (0x4C0 + i)).toNat.toUInt8⟩

theorem kdFile_decode : KernelDescriptor.decode kdFileBytes = fillKd := by decide +kernel

theorem codeImage_read_kd : codeImage.read kernelObject 64 = kdFileBytes := by
  unfold LaunchImage.read kdFileBytes
  apply congrArg ByteArray.mk
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.getElem_map, Array.getElem_range, Array.size_map, Array.size_range] at h1 ⊢
  rw [codeImage_byte0 (by unfold kernelObject; omega) (by unfold kernelObject; omega),
    show kernelObject + i - 0x10000 = 0x4C0 + i by unfold kernelObject; omega]

theorem codeImage_kd : KernelDescriptor.decode (codeImage.read kernelObject 64) = fillKd := by
  rw [codeImage_read_kd, kdFile_decode]

theorem fill_loadLaunch {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf) :
    loadLaunch (fillInputs A value buf) =
      .ok (loadedOf (fillInputs A value buf) fillCos fillCo fillCodeSegs (kargBytes A value) A
        buf) := by
  obtain ⟨hp, hco, hkd, hload, halign, _⟩ := parse_facts
  refine loadLaunch_raw_one (fillInputs A value buf) (fill_check A value buf) rfl hp hco ?_ hload
    rfl (by rw [kargBytes_size]; decide) ?_ rfl (by rw [h.size]; decide) rfl
  · show fillCo.kdOffset "fill_i32" ≠ 0
    rw [hkd]; decide
  · show kernargAddr % kernargAlign (entryOf fillCo "fill_i32") = 0
    rw [halign]; decide

theorem fill_loaded_kd {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf) :
    (loadedOf (fillInputs A value buf) fillCos fillCo fillCodeSegs (kargBytes A value) A
      buf).kd = fillKd := by
  obtain ⟨_, _, hkd, _⟩ := parse_facts
  show KernelDescriptor.decode ((fillImage A value buf).read
    ((codeBase + fillCo.kdOffset "fill_i32") % 2 ^ 64) 64) = fillKd
  rw [hkd]
  rw [show (codeBase + kdOff) % 2 ^ 64 = kernelObject by decide]
  rw [← codeImage_kd]
  congr 1
  apply read_congr
  intro i hi
  exact fillImage_byte_code h (by unfold kernelObject codeBase; omega)
    (by unfold kernelObject codeEnd; omega)

theorem fill_loaded_packet (A : Nat) (value : BitVec 32) (buf : ByteArray) :
    (loadedOf (fillInputs A value buf) fillCos fillCo fillCodeSegs (kargBytes A value) A
      buf).packet = fillPacket := by
  obtain ⟨_, _, hkd, _⟩ := parse_facts
  show { setup := 1, workgroupSize := ⟨32, 1, 1⟩, gridSize := ⟨32, 1, 1⟩,
         privateSegmentSize := 0, groupSegmentSize := 0,
         kernelObject := (codeBase + fillCo.kdOffset "fill_i32") % 2 ^ 64,
         kernargAddress := kernargAddr } = fillPacket
  rw [hkd]
  rfl

theorem fill_admit : admitGfx1250 DeviceConfig.mi455x fillPacket fillKd = .ok fillEntry := by
  kernel_rfl

/-- The launch theorem: `launch` succeeds with `fillLaunch`. -/
theorem fill_launch_ok {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf) :
    launch (fillInputs A value buf) = .ok (fillLaunch A value buf) := by
  have hl := fill_loadLaunch (value := value) h
  have he : admitGfx1250 (fillInputs A value buf).device
      (loadedOf (fillInputs A value buf) fillCos fillCo fillCodeSegs (kargBytes A value) A
        buf).packet
      (loadedOf (fillInputs A value buf) fillCos fillCo fillCodeSegs (kargBytes A value) A
        buf).kd = .ok fillEntry := by
    rw [fill_loaded_packet, fill_loaded_kd h]
    exact fill_admit
  have hd : (dispatchWavesOn (fillInputs A value buf).device fillEntry
      (loadedOf (fillInputs A value buf) fillCos fillCo fillCodeSegs (kargBytes A value) A
        buf).image).2.2 = none := by
    rw [show (fillInputs A value buf).device = DeviceConfig.mi455x from rfl, dispatch_indep]
    exact fillWaves_err
  rw [launch_of_loaded (fillInputs A value buf) hl rfl he rfl fillConfig_valid hd]
  have e1 : ∀ img, dispatchWavesOn (fillInputs A value buf).device fillEntry img = fillWaves :=
    dispatch_indep
  rw [e1]
  rfl

/-! ## The wave -/

/-- The fields of `RjIsa.Logic.Examples.Cdna5.Ready` for a wave of any configuration. -/
structure ReadyOn {c : WaveConfig} (s : WaveState c) : Prop where
  iss : RjIsa.Step.issuable s = true
  bank : s.vgprMsbMode = 0
  wm : ∀ l, ((RjIsa.Operand.execMaskP c).run (RjIsa.Operand.readLoc s)).getLsbD l = true →
    s.vgprWriteMaskView.getLsbD l = true
  pend : s.trap.pendingMemoryTrap = .none

theorem fillWave_pc : fillWave.pc = 0x11500#64 := by decide +kernel

/-- The entry PC is the code base plus the ELF address of `fill_i32` (`entryVaddr`). -/
theorem fillWave_pc_entry : fillWave.pc = BitVec.ofNat 64 (codeBase + entryVaddr) := by
  rw [fillWave_pc]; decide

theorem fillWave_s0 : fillWave.readCell (.sgpr 0) = BitVec.ofNat 32 kernargAddr := by
  decide +kernel

theorem fillWave_s1 : fillWave.readCell (.sgpr 1) = 0 := by decide +kernel

theorem fillWave_v0_all :
    ((List.range 32).all fun l => fillWave.readCell (.vgpr 0 l) == BitVec.ofNat 32 l) = true := by
  decide +kernel

theorem fillWave_v0 {l : Nat} (hl : l < 32) :
    fillWave.readCell (.vgpr 0 l) = BitVec.ofNat 32 l := by
  have h := List.all_eq_true.mp fillWave_v0_all l (List.mem_range.mpr hl)
  simpa using h

theorem fillWave_exec : fillWave.exec = 0xFFFFFFFF#64 := by decide +kernel

theorem fillWave_execMask :
    (RjIsa.Operand.execMaskP (fillEntry.config DeviceConfig.mi455x)).run
      (RjIsa.Operand.readLoc fillWave) = 0xFFFFFFFF#64 := by
  decide +kernel

theorem fillWave_mode : fillWave.mode = 0xF0#32 := by decide +kernel

theorem fillWave_wait : fillWave.wait = {} := by decide +kernel

theorem fillWave_sleep : fillWave.sleep.cycles = 0 := by decide +kernel

theorem fillWave_writeMask : fillWave.vgprWriteMaskView = 0xFFFFFFFF#64 := by decide +kernel

theorem fillWave_ready : ReadyOn fillWave := by
  refine ⟨by decide +kernel, by decide +kernel, fun l hl => ?_, by decide +kernel⟩
  rw [fillWave_execMask] at hl
  rw [fillWave_writeMask]
  exact hl

/-! ## The machine state -/

/-- The single-wave gfx1250 machine at the first instruction (`Run.lean`'s state). -/
def fillState (A : Nat) (value : BitVec 32) (buf : ByteArray) :
    Isa.cdna5.State (fillLaunch A value buf).config :=
  { slot := { wave := fillWave }, cu := { mem := (fillLaunch A value buf).memSys } }

theorem fillState_vm (A : Nat) (value : BitVec 32) (buf : ByteArray) :
    (fillState A value buf).cu.mem.vm =
      { layout := (fillImage A value buf).legacyLayout, mem := (fillImage A value buf).backing } :=
  rfl

theorem fillState_get (A : Nat) (value : BitVec 32) (buf : ByteArray) (a : Nat) :
    (fillState A value buf).cu.mem.vm.mem.get a = (fillImage A value buf).byte a := by
  rw [fillState_vm]
  simp [Backing.get, LaunchImage.backing]

theorem fillState_idle (A : Nat) (value : BitVec 32) (buf : ByteArray) :
    RjIsa.Logic.Cdna5.Idle (fillState A value buf) :=
  ⟨rfl, fillWave_sleep, fillWave_ready.pend⟩

theorem fillState_scripted (A : Nat) (value : BitVec 32) (buf : ByteArray) :
    Scripted (fillState A value buf).cu.mem.vm := fun _ => rfl

/-- The text words, from the file (`fill_i32` at file offset `0x500`). -/
theorem file_words :
    ((List.range textCode.size).all fun k =>
      BitVec.ofNat 32 (leValue ((Array.range 4).map fun i => objByte (0x500 + 4 * k + i))) ==
        textCode[k]!) = true := by
  decide +kernel

theorem fillState_loaded {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf) :
    RjIsa.Logic.Cdna5.Loaded 0x11500#64 textCode (fillState A value buf) := by
  have hsz : textCode.size = 15 := rfl
  refine ⟨by rw [hsz]; decide, fun k hk => ?_, ?_⟩
  · have hw := List.all_eq_true.mp file_words k (List.mem_range.mpr hk)
    simp only [beq_iff_eq] at hw
    rw [getElem!_pos textCode k hk] at hw
    rw [← hw]
    have hg : (fillState A value buf).cu.mem.vm.mem.getN (0x11500 + 4 * k) 4 =
        (Array.range 4).map fun i => objByte (0x500 + 4 * k + i) := by
      unfold Backing.getN
      apply Array.ext (by simp)
      intro j hj _
      simp only [Array.getElem_map, Array.getElem_range, Array.size_map, Array.size_range] at hj ⊢
      rw [fillState_get, fillImage_byte_code h (by unfold codeBase; omega)
        (by unfold codeEnd; omega), codeImage_byte1 (by omega) (by omega),
        show 0x11500 + 4 * k + j - 0x11000 = 0x500 + 4 * k + j by omega]
    show BitVec.ofNat 32 (leValue ((fillState A value buf).cu.mem.vm.mem.getN (0x11500 + 4 * k) 4)) = _
    rw [hg]
  · refine ⟨show 0 < 4096 by decide, fun x hx1 hx2 => ?_⟩
    have hb : (0x11500#64).toNat = 0x11500 := rfl
    simp only [RjIsa.Logic.MachineLift.lineOf, hsz, hb] at hx1 hx2
    have hx : x < 2 ^ 64 := by omega
    refine ⟨⟨_, legacyLayout_runOf? (fillImage A value buf) hx, rfl⟩, ?_⟩
    show (fillImage A value buf).legacyLayout.isCode x = true
    rw [legacyLayout_isCode, fillImage_codePages]
    have : x - x % 4096 = 0x11000 := by omega
    rw [this]
    decide

/-! ## Memory bytes and access facts -/

theorem fillState_kernarg {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf)
    {i : Nat} (hi : i < 12) :
    (fillState A value buf).cu.mem.vm.mem.get (kernargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytes A value) i) := by
  rw [fillState_get, fillImage_byte_kernarg h hi]

theorem fillState_buf {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf)
    {i : Nat} (hi : i < 128) :
    (fillState A value buf).cu.mem.vm.mem.get (A + i) = BitVec.ofNat 8 (byteAt buf i) := by
  rw [fillState_get, fillImage_byte_buf h hi]

theorem fillState_kernarg_read {A : Nat} {value : BitVec 32} {buf : ByteArray}
    {i : Nat} (hi : i < 12) :
    DataOk (fillState A value buf).cu.mem.vm.layout .read (kernargAddr + i) := by
  rw [fillState_vm]
  refine dataOk_legacy _ (by decide) (by unfold kernargAddr; omega) ?_
  rw [fillImage_codePages]
  have : (kernargAddr + i) - (kernargAddr + i) % 4096 = 0x400000 := by unfold kernargAddr; omega
  rw [this]
  decide

theorem fillState_buf_write {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf)
    {i : Nat} (hi : i < 128) :
    DataOk (fillState A value buf).cu.mem.vm.layout .write (A + i) := by
  have hc := h.code
  have hf := h.fits
  rw [fillState_vm]
  refine dataOk_legacy _ (by decide) (by omega) ?_
  rw [fillImage_codePages]
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne]
  intro he
  unfold codeBase codeEnd at hc
  omega

theorem fillState_kernarg_A {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf)
    {i : Nat} (hi : i < 8) :
    (fillState A value buf).cu.mem.vm.mem.get (kernargAddr + i) = BitVec.ofNat 8 (A >>> (8 * i)) := by
  rw [fillState_kernarg h (by omega), byteAt_kargBytes_lo A value hi]
  apply BitVec.eq_of_toNat_eq
  simp

theorem fillState_kernarg_value {A : Nat} {value : BitVec 32} {buf : ByteArray}
    (h : Contract A buf) {j : Nat} (hj : j < 4) :
    (fillState A value buf).cu.mem.vm.mem.get (kernargAddr + (8 + j)) =
      BitVec.ofNat 8 (value.toNat >>> (8 * j)) := by
  rw [fillState_kernarg h (by omega), byteAt_kargBytes_hi A value hj]
  apply BitVec.eq_of_toNat_eq
  simp

/-! ## The launch theorem -/

/-- The launch theorem: for every `A`, `value` and `buf` under `Contract`, the launch succeeds
with one wave at the entry PC, and the machine state at the first instruction has the facts the
region proofs assume (module docstring). -/
theorem fill_launch {A : Nat} {value : BitVec 32} {buf : ByteArray} (h : Contract A buf) :
    let L := fillLaunch A value buf
    let s0 := fillWave
    let st0 := fillState A value buf
    launch (fillInputs A value buf) = .ok L ∧
    L.config = fillConfig ∧ L.config ≠ RjIsa.Logic.Examples.Cdna5.cfg ∧
    L.waves = #[(fillSlot, s0)] ∧
    s0.pc = BitVec.ofNat 64 (codeBase + entryVaddr) ∧
    s0.readCell (.sgpr 0) = BitVec.ofNat 32 kernargAddr ∧ s0.readCell (.sgpr 1) = 0 ∧
    (∀ l, l < 32 → s0.readCell (.vgpr 0 l) = BitVec.ofNat 32 l) ∧
    s0.exec = 0xFFFFFFFF#64 ∧ s0.mode = 0xF0#32 ∧ s0.wait = {} ∧ ReadyOn s0 ∧
    st0 = { slot := { wave := s0 }, cu := { mem := L.memSys } } ∧
    RjIsa.Logic.Cdna5.Idle st0 ∧
    RjIsa.Logic.Cdna5.Loaded (BitVec.ofNat 64 (codeBase + entryVaddr)) textCode st0 ∧
    Scripted st0.cu.mem.vm ∧
    (∀ i, i < 12 → st0.cu.mem.vm.mem.get (kernargAddr + i) =
      BitVec.ofNat 8 (byteAt (kargBytes A value) i)) ∧
    (∀ i, i < 128 → st0.cu.mem.vm.mem.get (A + i) = BitVec.ofNat 8 (byteAt buf i)) ∧
    (∀ i, i < 12 → DataOk st0.cu.mem.vm.layout .read (kernargAddr + i)) ∧
    (∀ i, i < 128 → DataOk st0.cu.mem.vm.layout .write (A + i)) := by
  have hc : (fillLaunch A value buf).config = fillConfig := fillEntry_config
  exact ⟨fill_launch_ok h, hc, hc ▸ fillConfig_ne_cfg, fillWaves_eq,
    fillWave_pc_entry, fillWave_s0, fillWave_s1, fun l hl => fillWave_v0 hl, fillWave_exec,
    fillWave_mode, fillWave_wait, fillWave_ready, rfl, fillState_idle A value buf,
    fillState_loaded h, fillState_scripted A value buf, fun i hi => fillState_kernarg h hi,
    fun i hi => fillState_buf h hi, fun i hi => fillState_kernarg_read hi,
    fun i hi => fillState_buf_write h hi⟩

end RjLLVM.Fill
