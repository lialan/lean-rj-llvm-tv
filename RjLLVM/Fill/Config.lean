-- SPDX-License-Identifier: MIT
import RjIsa.Launch
import RjIsa.Machine.Cdna5.Isa

/-!
# The wave configuration, the descriptor literal and `ReadyOn`

These definitions do not depend on a code object. They were in `RjLLVM.Fill.Launch`, which
imports the ELF parse of `fill_i32` (`RjLLVM.Fill.Parse`). The generic modules (the launch of the
elementwise kernels, the entry assumption `RjLLVM.Gen.AbiEntry`) import this module instead, so
that the default build does not check an ELF parse.

* `fillKd`: the kernel descriptor of `fill_i32` (a literal);
* `fillConfig`: the wave configuration of the launch: wave32 gfx1250 with 128 SGPRs and 16 VGPRs
  and the CU's 128-word SGPR block;
* `ReadyOn`: the fields of `RjIsa.Logic.Examples.Cdna5.Ready` for a wave of any configuration.
-/

namespace RjLLVM.Fill

open RjIsa RjIsa.Launch RjIsa.Machine

/-- The kernel descriptor at `0x104C0` of `fixtures/fill_i32/kernel.hsaco`. -/
def fillKd : KernelDescriptor :=
  { groupSegmentFixedSize := 0, privateSegmentFixedSize := 0, kernargSize := 12,
    entryOffset := 0x1040#64, rsrc3 := 16, rsrc1 := 3222208512, rsrc2 := 132,
    codeProperties := 1032, kernargPreload := 0 }

/-- The wave configuration of the launch. -/
def fillConfig : WaveConfig :=
  { arch := .gfx1250, waveSize := .w32, numSgprs := 128, numVgprs := 16, accumOffset := 0,
    semantics := .compatibility, hostFlags := 0, sgprsPerWf := some 128 }

/-- The fields of `RjIsa.Logic.Examples.Cdna5.Ready` for a wave of any configuration. -/
structure ReadyOn {c : WaveConfig} (s : WaveState c) : Prop where
  iss : RjIsa.Step.issuable s = true
  bank : s.vgprMsbMode = 0
  wm : ∀ l, ((RjIsa.Operand.execMaskP c).run (RjIsa.Operand.readLoc s)).getLsbD l = true →
    s.vgprWriteMaskView.getLsbD l = true
  pend : s.trap.pendingMemoryTrap = .none

end RjLLVM.Fill
