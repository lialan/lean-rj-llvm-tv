-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneLoad
import RjLLVM.Add3Kernel.Code
import RjLLVM.ISA.FillBody
import RjIsa.Logic.Cdna5.Auto.Ternary
import RjIsa.Logic.Cdna5.Auto.Lanes
import RjIsa.Logic.Cdna5.Auto.Closer

/-!
# `add3_i32`: the instructions of the body region

Each instruction of `bodyCode` (at any placement `b`) in the form the run-invariant steps of
`RjIsa.Logic.Cdna5.Lift.LaneLoad` take, closed by evaluation of the decoder and the bodies:

| Word | Instruction | Lemma |
|---|---|---|
| 0 | `s_load_b256 s[4:11], s[0:1], 0x0 nv` | `bodyLoadK` (`LoadOk`, 8 dwords into `s4`) |
| 2 | `s_wait_kmcnt 0` | `bodyWaitK` |
| 3 | `s_clause 2` | `bodyClause` (no write, no wait) |
| 4 | `global_load_b32 v1, v0, s[6:7] scale_offset` | `bodyLoadA` (`LLoadAt`) |
| 7 | `global_load_b32 v2, v0, s[8:9] scale_offset` | `bodyLoadB` |
| 10 | `global_load_b32 v3, v0, s[10:11] scale_offset` | `bodyLoadC` |
| 13 | `s_wait_loadcnt 0` | `bodyWaitL` |
| 14 | `v_add3_u32 v1, v2, v1, v3` | `bodyAdd3` (`wTernary`, sources `v2`, `v1`, `v3`) |
| 16 | `global_store_b32 v0, v1, s[4:5] scale_offset` | `bodyStore` (`LStoreAt`) |
-/

set_option maxRecDepth 100000

namespace RjLLVM.Add3Kernel

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
  RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift

-- The launch's register counts: `add3_i32`'s descriptor gives those of `fill_i32` (`fillRegs`:
-- 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

set_option maxHeartbeats 4000000 in
theorem bodyLoadK (b : BitVec 64) : LoadOk b bodyCode 0 2 4 8 (sA 0 0) :=
  ⟨by decide, ⟨{ cls := 266, words := #[0xF4106100#32, 0xF8000000#32] }, _, _, _, by rfl, rfl, rfl,
    rfl, rfl, rfl, fun _ => rfl⟩, by decide, by decide, by decide, RjLLVM.Fill.sA_cells' 0 0⟩

set_option maxHeartbeats 4000000 in
theorem bodyWaitK (b : BitVec 64) :
    InstOkW b bodyCode 2 1 wNone (some (Glue.Cdna5.ScalarCtrl.waitTarget 175 0)) :=
  instOkW_wait (d := { cls := 175, words := #[0xbfc70000#32] }) (by decide) (by decide) (by decide)
    (by rfl) rfl (fun _ => rfl)

set_option maxHeartbeats 4000000 in
theorem bodyClause (b : BitVec 64) : InstOk b bodyCode 3 1 wNone :=
  instOk_empty (d := { cls := 141, words := #[0xBF850002#32] }) (by decide) (by decide) (by decide)
    (by rfl) rfl (fun _ => rfl)

set_option maxHeartbeats 4000000 in
theorem bodyLoadA (b : BitVec 64) : LLoadAt b bodyCode 4 3 1 6 0 4 0 :=
  lloadAt_of (d := { cls := 1539, words := #[0xEE050006#32, 0x00010001#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl ⟨by decide, by decide, rfl, by decide⟩ (by decide) (by decide) rfl
    (by decide) rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
theorem bodyLoadB (b : BitVec 64) : LLoadAt b bodyCode 7 3 2 8 0 4 0 :=
  lloadAt_of (d := { cls := 1539, words := #[0xEE050008#32, 0x00010002#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl ⟨by decide, by decide, rfl, by decide⟩ (by decide) (by decide) rfl
    (by decide) rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
theorem bodyLoadC (b : BitVec 64) : LLoadAt b bodyCode 10 3 3 10 0 4 0 :=
  lloadAt_of (d := { cls := 1539, words := #[0xEE05000A#32, 0x00010003#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl ⟨by decide, by decide, rfl, by decide⟩ (by decide) (by decide) rfl
    (by decide) rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
theorem bodyWaitL (b : BitVec 64) :
    InstOkW b bodyCode 13 1 wNone (some (Glue.Cdna5.ScalarCtrl.waitTarget 171 0)) :=
  instOkW_wait (d := { cls := 171, words := #[0xbfc00000#32] }) (by decide) (by decide) (by decide)
    (by rfl) rfl (fun _ => rfl)

set_option maxHeartbeats 4000000 in
/-- `v_add3_u32 v1, v2, v1, v3`: the sources in the order `v2`, `v1`, `v3`. -/
theorem bodyAdd3 (b : BitVec 64) :
    InstOk b bodyCode 14 2 (wTernary 1 lane_add3_u32 (.vgpr 2) (.vgpr 1) (.vgpr 3)) :=
  instOk_ternary (d := { cls := 836, words := #[0xD6550001#32, 0x040E0302#32] }) (by decide)
    (by decide) (by decide) (by rfl) rfl rfl rfl rfl mirrorT_add3_u32 (by body_rfl) rfl
    (srcIs_reg (by decide)) (srcIs_reg (by decide)) (srcIs_reg (by decide))

set_option maxHeartbeats 4000000 in
theorem bodyStore (b : BitVec 64) : LStoreAt b bodyCode 16 3 1 4 0 1 4 0 :=
  lstoreAt_of (d := { cls := 1545, words := #[0xEE068004#32, 0x00810000#32, 0x0#32] }) (by decide)
    (by rfl) rfl rfl rfl rfl (.inl rfl) ⟨by decide, by decide, rfl, by decide⟩ (by decide)
    (by decide) rfl rfl rfl (by decide) rfl

end RjLLVM.Add3Kernel
