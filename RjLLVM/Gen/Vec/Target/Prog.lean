-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Defs

/-!
# The vector class, target side: the body as a program

The body of a vector kernel is a straight-line list of instructions (`VTI`):

| `VTI` | Instructions |
|---|---|
| `ti i` | the elementwise subset that the vector bodies use (`RjLLVM.Gen.Target.TI`): `s_load_b32/b64/b96/b128/b256`, `s_wait_kmcnt`, `s_wait_loadcnt`, `s_clause`, `s_delay_alu`, `v_mov_b32`, `v_lshlrev_b32`, `v_add_nc_u32`, `v_and/or/xor_b32`, the VOPD pairs of `v_dual_mov_b32`, `v_dual_lshlrev_b32`, `v_dual_add_nc_u32` |
| `gload n D S V sz off` | `global_load_u8` (`sz = 1`), `global_load_u16` (2), `global_load_b32` (4) `vD, vV, s[S:S+1] offset:off` |
| `gstore n S V R sz off` | `global_store_b16` (2), `global_store_b32` (4), `global_store_b96` (12), `global_store_b128` (16) `vV, v[R ..], s[S:S+1] offset:off` |
| `pkmax n D a c` | `v_pk_max_i16 vD, a, c` (no modifiers) |
| `cvtu16 n D a` | `v_cvt_u32_u16_e32 vD, a.l` |
| `cvtbyte N n D a` | `v_cvt_f32_ubyteN_e32 vD, a` |

The memory instructions have no `scale_offset`: lane `l` accesses `s[S:S+1] + sext(v[V][l]) +
off` (`laneAddrs s S V 1 (BitVec.ofNat 64 off)`).

`VTI.wave`, `VTI.mem`: the wave and the bytes after the instruction; `VTI.Pre`: the run-time
requirement of its step (a satisfied wait, ascending lane slots and allowed bytes for a memory
access, `bodyMode` for `v_cvt_f32_ubyteN`). `vtrun`, `VTPre` chain them over a list.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target (TI)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-- An instruction of a vector body (module docstring). -/
inductive VTI where
  | ti (i : TI)
  | gload (n D S V sz off : Nat)
  | gstore (n S V R sz off : Nat)
  | pkmax (n D : Nat) (a c : SrcK)
  | cvtu16 (n D : Nat) (a : SrcK)
  | cvtbyte (N n D : Nat) (a : SrcK)
  deriving DecidableEq, Repr

namespace VTI

/-- The size in words. -/
def size : VTI → Nat
  | .ti i => i.size
  | .gload n .. => n
  | .gstore n .. => n
  | .pkmax n .. => n
  | .cvtu16 n .. => n
  | .cvtbyte _ n .. => n

/-- The offset field of a memory instruction as the 64-bit value the address adds. -/
abbrev io (off : Nat) : BitVec 64 := BitVec.ofNat 64 off

/-- The wave after the instruction. -/
def wave : VTI → WaveState cfg → Bytes → WaveState cfg
  | .ti i, s, M => i.wave s M
  | .gload n D S V sz off, s, M =>
    issuePost s (vloadW M (execOf s) (laneAddrs s S V 1 (io off)) D sz) n
  | .gstore n .., s, _ => issuePost s [] n
  | .pkmax n D a c, s, _ => issuePost s (wBinary D pkMaxLane a c s) n
  | .cvtu16 n D a, s, _ => issuePost s (wUnary D cvtU16Lane a s) n
  | .cvtbyte N n D a, s, _ => issuePost s (wUnary D (f32Byte N) a s) n

/-- The bytes after the instruction. -/
def mem : VTI → WaveState cfg → Bytes → Bytes
  | .ti i, s, M => i.mem s M
  | .gstore _ S V R sz off, s, M =>
    lstoreMem M (execOf s) (laneAddrs s S V 1 (io off)) sz (laneByte s R)
  | _, _, M => M

/-- The run-time requirement of the step on the counters `w`, the layout `L` and the wave `s`. -/
def Pre (w : WaitCounters) (L : Layout) : VTI → WaveState cfg → Prop
  | .ti i, s => i.Pre w L s
  | .gload _ _ S V sz off, s => LaneAsc (execOf s) (laneAddrs s S V 1 (io off)) sz ∧
    ∀ l < 32, (execOf s).getLsbD l = true → AccessOk L ⟨.read, laneAddr s S V 1 (io off) l, sz⟩
  | .gstore _ S V _ sz off, s => LaneAsc (execOf s) (laneAddrs s S V 1 (io off)) sz ∧
    ∀ l < 32, (execOf s).getLsbD l = true → AccessOk L ⟨.write, laneAddr s S V 1 (io off) l, sz⟩
  | .cvtbyte .., s => s.mode = bodyMode
  | _, _ => True

end VTI

/-- The exit wave and bytes of a list. -/
def vtrun : List VTI → WaveState cfg × Bytes → WaveState cfg × Bytes
  | [], x => x
  | i :: P, (s, M) => vtrun P (i.wave s M, i.mem s M)

/-- The run-time requirements of a list's run. -/
def VTPre (w : WaitCounters) (L : Layout) : List VTI → WaveState cfg × Bytes → Prop
  | [], _ => True
  | i :: P, (s, M) => i.Pre w L s ∧ VTPre w L P (i.wave s M, i.mem s M)

end RjLLVM.Gen.Vec.Target
