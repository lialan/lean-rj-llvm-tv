-- SPDX-License-Identifier: MIT
import RjIsa.State.Cdna5

/-!
# The register counts of the `fill_i32` launch

The launch's wave configuration (`RjLLVM.Fill.fillConfig`, from the kernel descriptor and the
mi455x device) has 128 SGPRs and 16 VGPRs. `fillRegs` is that pair as a `Gfx1250Regs` instance,
so `WaveConfig.gfx1250R` at `fillRegs` is the launch's configuration. The `fill_i32` proofs use it
as a local instance: their register facts (`okWrite`, register bounds) hold for these counts only.
-/

namespace RjLLVM.ISA

/-- 128 SGPRs, 16 VGPRs. -/
def fillRegs : RjIsa.Gfx1250Regs := ⟨127, 15⟩

end RjLLVM.ISA
