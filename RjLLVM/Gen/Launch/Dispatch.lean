-- SPDX-License-Identifier: MIT
import RjLLVM.Fill.Launch
import RjLLVM.ISA.FillRegs
import RjLLVM.Tactic

/-!
# Elementwise kernels: admission and dispatch, for every descriptor of the class

The launch of an elementwise kernel (`RjLLVM.Gen.ewInputs`) sends one packet: one dimension,
grid and workgroup `(32,1,1)`, no private or group segment, the kernarg segment at `0x400000`.
The kernel descriptor of every kernel of the class is `ewKd ksz eoff r3`: the descriptor of
`fill_i32` (`RjLLVM.Fill.fillKd`) but for three fields:

* `kernargSize := ksz`, the size of the explicit kernarg bytes;
* `entryOffset := eoff`, the offset of the entry from the descriptor;
* `rsrc3 := r3` (`COMPUTE_PGM_RSRC3`; `-O0` code sets a different value).

`rsrc1` (16 VGPRs, the SGPR granule 0), `rsrc2` (two user SGPRs: the kernarg pointer; the
work-item id in `v0`), `codeProperties` and the zero segment sizes are fixed. A code object with
another value fails the per-kernel check `ObjFacts.kd` (an evaluation), not this file.

For such a descriptor at `ko`, `admitGfx1250` gives `ewEntry ko ksz eoff r3` (`ew_admit`), its
wave configuration is `RjLLVM.Fill.fillConfig` (`ewEntry_config`), and the dispatch gives one
wave, `ewWave ko ksz eoff r3`, in slot `ewSlot` (`ewWaves_eq`). The proofs are kernel
evaluations with the parameters free (`kernel_rfl`): nothing in admission or dispatch branches on
them.

The wave is the wave of a reference descriptor (`refWave`) with the PC `ko + eoff`
(`ewWave_eq`). The facts about the registers, EXEC, MODE, the wait counters and `ReadyOn` are
evaluated once, on `refWave`.
-/

namespace RjLLVM.Gen

open RjIsa RjIsa.Launch RjIsa.Machine

set_option maxRecDepth 100000

/-- The code base of the launch (`LaunchInputs.codeBase`'s default). -/
def ewCodeBase : Nat := 0x10000

/-- The kernarg address of the launch (`LaunchInputs.kernargAddress`'s default). -/
def ewKargAddr : Nat := 0x400000

/-- The kernel descriptor of the class (module docstring). -/
def ewKd (ksz : Nat) (eoff : BitVec 64) (r3 : Nat) : KernelDescriptor :=
  { groupSegmentFixedSize := 0, privateSegmentFixedSize := 0, kernargSize := ksz,
    entryOffset := eoff, rsrc3 := r3, rsrc1 := 3222208512, rsrc2 := 132,
    codeProperties := 1032, kernargPreload := 0 }

/-- `fill_i32`'s descriptor is of the class. -/
theorem fillKd_eq : RjLLVM.Fill.fillKd = ewKd 12 0x1040#64 16 := rfl

/-- The AQL packet of the launch, the descriptor at `ko`. -/
def ewPacket (ko : Nat) : AqlPacket :=
  { setup := 1, workgroupSize := ⟨32, 1, 1⟩, gridSize := ⟨32, 1, 1⟩, privateSegmentSize := 0,
    groupSegmentSize := 0, kernelObject := ko, kernargAddress := ewKargAddr }

/-- The admitted dispatch. -/
def ewEntry (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) : DispatchEntry :=
  { dispatchId := 1, kernelObject := ko, kd := ewKd ksz eoff r3,
    entryPc := BitVec.ofNat 64 ko + eoff, waveSize := 32, wfsPerWg := 1, totalWgs := 1,
    gridSize := ⟨32, 1, 1⟩, gridWgs := ⟨1, 1, 1⟩, workgroupSize := ⟨32, 1, 1⟩,
    sgprsPerWf := 128, vgprsPerWf := 16, accumVgprBase := 0, numUserSgprs := 2,
    kernargAddr := ewKargAddr, kernargSize := ksz, privateSegmentFixedSize := 0,
    groupSegmentFixedSize := 0, initialMode := 0xf0#32, scratchBacking := 0,
    queuePacketId := 0, queueId := 1, processId := 0, clusterSize := ⟨1, 1, 1⟩,
    clusterCount := ⟨1, 1, 1⟩, gridYzValid := false,
    namedBarriers := min (bits r3 14 3 * 4) 16, scratchWaveLimitPerSe := none }

theorem ew_admit (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    admitGfx1250 DeviceConfig.mi455x (ewPacket ko) (ewKd ksz eoff r3) =
      .ok (ewEntry ko ksz eoff r3) := by
  kernel_rfl

theorem ewEntry_config (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    (ewEntry ko ksz eoff r3).config DeviceConfig.mi455x = RjLLVM.Fill.fillConfig := by
  kernel_rfl

theorem fillConfig_valid : RjLLVM.Fill.fillConfig.Valid := by decide

theorem ewEntry_valid (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    ((ewEntry ko ksz eoff r3).config DeviceConfig.mi455x).Valid := by
  rw [ewEntry_config]; exact fillConfig_valid

/-- The configuration is `WaveConfig.gfx1250R` at `fillRegs` (128 SGPRs, 16 VGPRs). -/
theorem fillConfig_regs : RjLLVM.Fill.fillConfig = @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs := rfl

/-- The dispatch: placements, waves, error. It does not read the image (no kernarg preload), so
it is stated for the default image (`ewDispatch_indep`). -/
def ewWaves (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    Array WgPlacement × Array (WaveSlot × WaveState ((ewEntry ko ksz eoff r3).config DeviceConfig.mi455x)) ×
      Option LaunchError :=
  dispatchWavesOn DeviceConfig.mi455x (ewEntry ko ksz eoff r3) default

theorem ewDispatch_indep (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) (img : LaunchImage) :
    dispatchWavesOn DeviceConfig.mi455x (ewEntry ko ksz eoff r3) img = ewWaves ko ksz eoff r3 := by
  unfold ewWaves
  kernel_rfl

theorem ewWaves_err (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    (ewWaves ko ksz eoff r3).2.2 = none := by
  kernel_rfl

theorem ewWaves_size (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    (ewWaves ko ksz eoff r3).2.1.size = 1 := by
  kernel_rfl

theorem ewWaves_pos (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    0 < (ewWaves ko ksz eoff r3).2.1.size := by
  rw [ewWaves_size]; decide

/-- The one wave's slot. -/
def ewSlot (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) : WaveSlot :=
  ((ewWaves ko ksz eoff r3).2.1[0]'(ewWaves_pos ko ksz eoff r3)).1

/-- The one wave. -/
def ewWave (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    WaveState ((ewEntry ko ksz eoff r3).config DeviceConfig.mi455x) :=
  ((ewWaves ko ksz eoff r3).2.1[0]'(ewWaves_pos ko ksz eoff r3)).2

theorem ewWaves_eq (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    (ewWaves ko ksz eoff r3).2.1 = #[(ewSlot ko ksz eoff r3, ewWave ko ksz eoff r3)] := by
  apply Array.ext
  · rw [ewWaves_size]; rfl
  · intro i h1 _
    have hi : i = 0 := by rw [ewWaves_size] at h1; omega
    subst hi
    rfl

/-! ## The reference wave -/

/-- The wave of the `add3_i32` descriptor (`ko = 0x105C0`, 32 kernarg bytes, entry offset
`0x1040`, `rsrc3 = 16`). -/
def refWave : WaveState ((ewEntry 0x105C0 32 0x1040#64 16).config DeviceConfig.mi455x) :=
  ewWave 0x105C0 32 0x1040#64 16

/-- Every wave of the class is the reference wave at another PC. -/
theorem ewWave_eq (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat) :
    ewWave ko ksz eoff r3 = { refWave with pc := BitVec.ofNat 64 ko + eoff } := by
  kernel_rfl

section
variable (ko ksz : Nat) (eoff : BitVec 64) (r3 : Nat)

theorem ewWave_pc : (ewWave ko ksz eoff r3).pc = BitVec.ofNat 64 ko + eoff := by
  rw [ewWave_eq]

theorem refWave_s0 : refWave.readCell (.sgpr 0) = BitVec.ofNat 32 ewKargAddr := by
  decide +kernel

theorem ewWave_s0 : (ewWave ko ksz eoff r3).readCell (.sgpr 0) = BitVec.ofNat 32 ewKargAddr := by
  rw [ewWave_eq]; exact refWave_s0

theorem refWave_s1 : refWave.readCell (.sgpr 1) = 0 := by decide +kernel

theorem ewWave_s1 : (ewWave ko ksz eoff r3).readCell (.sgpr 1) = 0 := by
  rw [ewWave_eq]; exact refWave_s1

theorem refWave_v0_all :
    ((List.range 32).all fun l => refWave.readCell (.vgpr 0 l) == BitVec.ofNat 32 l) = true := by
  decide +kernel

theorem ewWave_v0 {l : Nat} (hl : l < 32) :
    (ewWave ko ksz eoff r3).readCell (.vgpr 0 l) = BitVec.ofNat 32 l := by
  rw [ewWave_eq]
  have h := List.all_eq_true.mp refWave_v0_all l (List.mem_range.mpr hl)
  exact (by simpa using h : refWave.readCell (.vgpr 0 l) = BitVec.ofNat 32 l)

theorem refWave_exec : refWave.exec = 0xFFFFFFFF#64 := by decide +kernel

theorem ewWave_exec : (ewWave ko ksz eoff r3).exec = 0xFFFFFFFF#64 := by
  rw [ewWave_eq]; exact refWave_exec

theorem refWave_mode : refWave.mode = 0xF0#32 := by decide +kernel

theorem ewWave_mode : (ewWave ko ksz eoff r3).mode = 0xF0#32 := by
  rw [ewWave_eq]; exact refWave_mode

theorem refWave_wait : refWave.wait = {} := by decide +kernel

theorem ewWave_wait : (ewWave ko ksz eoff r3).wait = {} := by
  rw [ewWave_eq]; exact refWave_wait

theorem refWave_sleep : refWave.sleep.cycles = 0 := by decide +kernel

theorem ewWave_sleep : (ewWave ko ksz eoff r3).sleep.cycles = 0 := by
  rw [ewWave_eq]; exact refWave_sleep

theorem refWave_execMask :
    (RjIsa.Operand.execMaskP ((ewEntry 0x105C0 32 0x1040#64 16).config DeviceConfig.mi455x)).run
      (RjIsa.Operand.readLoc refWave) = 0xFFFFFFFF#64 := by
  decide +kernel

theorem refWave_writeMask : refWave.vgprWriteMaskView = 0xFFFFFFFF#64 := by decide +kernel

theorem refWave_ready : RjLLVM.Fill.ReadyOn refWave := by
  refine ⟨by decide +kernel, by decide +kernel, fun l hl => ?_, by decide +kernel⟩
  rw [refWave_execMask] at hl
  rw [refWave_writeMask]
  exact hl

theorem ewWave_ready : RjLLVM.Fill.ReadyOn (ewWave ko ksz eoff r3) := by
  rw [ewWave_eq]
  have h := refWave_ready
  exact ⟨h.iss, h.bank, h.wm, h.pend⟩

end

end RjLLVM.Gen
