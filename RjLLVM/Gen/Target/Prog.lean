-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneLoad
import RjLLVM.Gen.Target.BLoad
import RjLLVM.ISA.FillKernel
import RjLLVM.Gen.Spec
import RjIsa.Logic.Cdna5.Auto.Ternary
import RjIsa.Logic.Cdna5.Auto.Lanes
import RjIsa.Logic.Cdna5.Auto.Closer
import RjIsa.Logic.Cdna5.Auto.Vint
import RjIsa.Logic.Cdna5.Auto.SaluLanes
import RjLLVM.Gen.Target.SaluFacts
import RjLLVM.Gen.Target.Vopd

/-!
# Elementwise kernels, target side: the body as a program

The body region of an elementwise kernel is a straight-line list of instructions of a fixed set
(`TI`). Each `TI` names the decoded fields the proofs need (destination, sources, SADDR pair,
VGPR offset, offset) and has

* a fact `TI.Ok b code k`: the decoded instruction at word `k` of `code` issues as the
  closed-form step of `RjIsa.Logic.Cdna5.Lift.LaneLoad` (`LoadOk`, `InstOkW`, `LLoadAt`, `LStoreAt`); for a
  given body these facts are closed by evaluation (`RjLLVM.Gen.Target.Check`, `tgt_facts`);
* its wave and bytes after the step (`TI.wave`, `TI.mem`), and the run-time requirement of the
  step (`TI.Pre`: a satisfied wait, completing accesses, ascending lane addresses).

`trun_reach` chains the steps over a list (`BodyFacts`): from the run invariant `MInv` at the
region's entry the machine region reaches its exit, where `MInv` holds with the wave and bytes of
`trun`. `RjLLVM.Gen.Target.Analyze` proves `TPre` and the values at the exit from an abstract
interpretation of the list.

The supported instructions:

| `TI` | Instructions |
|---|---|
| `sload` | `s_load_b32/b64/b96/b128/b256 s[D..], s[S:S+1], off` |
| `wait` | `s_wait_kmcnt imm`, `s_wait_loadcnt imm` (installs a wait target) |
| `nop` | `s_clause`, `s_delay_alu`, `s_wait_xcnt`, `global_prefetch_b8`, `flat_prefetch_b8`, `s_prefetch_data` (no write, no target) |
| `smov` | `s_mov_b64 s[D:D+1], s[S:S+1]` |
| `vmov` | `v_mov_b32_e32 vD, src` |
| `vbin (.bin _)` | `_e32` and `_e64` of `v_xor/and/or_b32`, `v_add/sub/subrev_nc_u32`, `v_lshlrev/lshrrev_b32`, `v_ashrrev_i32`, `v_min/max_i32/u32`; `v_mul_lo_u32` (`VBin`) |
| `vbin (.un _)` | `v_not_b32_e32/e64`, `v_mov_b32_e64` (`VUn`; the second source is not read) |
| `vbin (.s _)` | `s_mov_b32`, `s_mul_i32`, and the SALU operations with an SCC write: `s_add/sub_co_u32/i32`, the bitwise operations, the shifts, `s_bfe_u32/i32`, `s_min/max_i32/u32`, `s_lshl{1..4}_add_u32`, `s_not_b32`, `s_abs_i32` (`SOp`; the destination is `sD`) |
| `vbin (.dual ..)` | a VOPD pair (`v_dual_*`, VOPD and VOPD3) of two integer slots (`DOp`): `v_dual_mov_b32`, `v_dual_add_nc_u32`, `v_dual_sub_nc_u32`, `v_dual_lshlrev/lshrrev_b32`, `v_dual_ashrrev_i32`, `v_dual_max/min_i32`, `v_dual_bitop2_b32`; X into `vD`, Y into `vDY`, both read before either writes |

The one-source VALU and the SALU operations are operations of `vbin` (`VOp`), not constructors of
`TI`: the proofs of `RjLLVM.Refinement` match on the constructors of `TI`, and they treat each
ALU constructor through `InstOkW` and `postW` with an arbitrary write list.
| `vtern` | `v_add3_u32`, `v_lshl_or_b32`, `v_mad_u32`, `v_or3_b32`, `v_xor3_b32`, `v_and_or_b32`, `v_lshl_add_u32`, `v_add_lshl_u32`, `v_bfe_u32`, `v_minmax/maxmin_i32/u32`, `v_med3_i32/u32`, `v_bitop3_b32` (`VTern`) |
| `lload` | `global_load_b32 vD, vV, s[S:S+1] scale_offset` |
| `lstore` | `global_store_b32 vV, vR, s[S:S+1] scale_offset` |
| `bload` | `buffer_load_b32 vD, vV, s[R:R+3], null offen offset:c` |
| `bstore` | `buffer_store_b32 vS, vV, s[R:R+3], null offen offset:c` |
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift

-- The launch's register counts (`fillRegs`: 128 SGPRs, 16 VGPRs).
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

/-! ## The VALU operations -/

/-! ### Lane functions in closed form -/

theorem toNat_and31' (x : BitVec 32) : (x &&& (31 : BitVec 32)).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and, show (31 : BitVec 32).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem xor_bias2 (x : BitVec 32) : x ^^^ 2147483648#32 ^^^ 2147483648#32 = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem uminimum_eq (a b : BitVec 32) : RjArith.Int.ArithBits.uminimum a b = uminV a b := by
  unfold RjArith.Int.ArithBits.uminimum uminV
  apply BitVec.eq_of_toNat_eq
  by_cases h1 : b.ult a = true
  · rw [if_pos h1]
    have : b.toNat < a.toNat := by simpa [BitVec.ult] using h1
    have h2 : ¬ a ≤ b := by rw [BitVec.le_def]; omega
    rw [if_neg h2]
  · rw [if_neg h1]
    have : ¬ b.toNat < a.toNat := by simpa [BitVec.ult] using h1
    by_cases h2 : a ≤ b
    · rw [if_pos h2]
    · rw [if_neg h2]; rw [BitVec.le_def] at h2; omega

theorem umaximum_eq (a b : BitVec 32) : RjArith.Int.ArithBits.umaximum a b = umaxV a b := by
  unfold RjArith.Int.ArithBits.umaximum umaxV
  apply BitVec.eq_of_toNat_eq
  by_cases h1 : a.ult b = true
  · rw [if_pos h1]
    have : a.toNat < b.toNat := by simpa [BitVec.ult] using h1
    have h2 : a ≤ b := by rw [BitVec.le_def]; omega
    rw [if_pos h2]
  · rw [if_neg h1]
    have : ¬ a.toNat < b.toNat := by simpa [BitVec.ult] using h1
    by_cases h2 : a ≤ b
    · rw [if_pos h2]; rw [BitVec.le_def] at h2; omega
    · rw [if_neg h2]

theorem xor_zero32 (x : BitVec 32) : x ^^^ (0 : BitVec 32) = x := BitVec.xor_zero

theorem lane_min_i32_eq (x y : BitVec 32) : lane_min_i32 x y = sminV x y := by
  simp [lane_min_i32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, uminimum_eq, sminV,
    sbias, RjArith.Int.MinMax.Op.readsC, RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_max_i32_eq (x y : BitVec 32) : lane_max_i32 x y = smaxV x y := by
  simp [lane_max_i32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, umaximum_eq, smaxV,
    sbias, RjArith.Int.MinMax.Op.readsC, RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_min_u32_eq (x y : BitVec 32) : lane_min_u32 x y = uminV x y := by
  simp [lane_min_u32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, uminimum_eq,
    RjArith.Int.MinMax.Op.readsC, RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_max_u32_eq (x y : BitVec 32) : lane_max_u32 x y = umaxV x y := by
  simp [lane_max_u32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, umaximum_eq,
    RjArith.Int.MinMax.Op.readsC, RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_minmax_u32_eq (x y z : BitVec 32) : lane_minmax_u32 x y z = umaxV (uminV x y) z := by
  simp [lane_minmax_u32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, uminimum_eq,
    umaximum_eq, RjArith.Int.MinMax.Op.readsC, RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_maxmin_u32_eq (x y z : BitVec 32) : lane_maxmin_u32 x y z = uminV (umaxV x y) z := by
  simp [lane_maxmin_u32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, uminimum_eq,
    umaximum_eq, RjArith.Int.MinMax.Op.readsC, RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_minmax_i32_eq (x y z : BitVec 32) : lane_minmax_i32 x y z = smaxV (sminV x y) z := by
  simp [lane_minmax_i32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, uminimum_eq,
    umaximum_eq, smaxV, sminV, sbias, xor_bias2, RjArith.Int.MinMax.Op.readsC,
    RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_maxmin_i32_eq (x y z : BitVec 32) : lane_maxmin_i32 x y z = sminV (smaxV x y) z := by
  simp [lane_maxmin_i32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, uminimum_eq,
    umaximum_eq, smaxV, sminV, sbias, xor_bias2, RjArith.Int.MinMax.Op.readsC,
    RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_med3_u32_eq (x y z : BitVec 32) :
    lane_med3_u32 x y z = umaxV (uminV (umaxV x y) z) (uminV x y) := by
  simp [lane_med3_u32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, uminimum_eq,
    umaximum_eq, RjArith.Int.MinMax.Op.readsC, RjArith.Int.MinMax.Op.isAddSelect]

theorem lane_med3_i32_eq (x y z : BitVec 32) :
    lane_med3_i32 x y z = smaxV (sminV (smaxV x y) z) (sminV x y) := by
  simp [lane_med3_i32, RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select, uminimum_eq,
    umaximum_eq, smaxV, sminV, sbias, xor_bias2, RjArith.Int.MinMax.Op.readsC,
    RjArith.Int.MinMax.Op.isAddSelect]

/-- The arithmetic shift of the model (`RjArith.Int.shiftLane32`): a logical shift between two
XORs with the sign mask. -/
theorem ashr_sign_eq (n y : BitVec 32) :
    ((y ^^^ (if y >>> 31 != 0#32 then 0xffffffff#32 else 0#32)) >>> n) ^^^
      (if y >>> 31 != 0#32 then 0xffffffff#32 else 0#32) = y.sshiftRight n.toNat := by
  have hm : (y >>> 31 != 0#32) = y.msb := by
    rw [BitVec.msb_eq_decide]
    have h1 : (y >>> 31).toNat = y.toNat / 2 ^ 31 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h2 := y.isLt
    by_cases h : 2 ^ 31 ≤ y.toNat
    · have : y >>> 31 ≠ 0#32 := fun h0 => by
        have := congrArg BitVec.toNat h0; rw [h1] at this; simp at this; omega
      simp [this, h]
    · have : y >>> 31 = 0#32 := BitVec.eq_of_toNat_eq (by rw [h1]; simp; omega)
      simp [this]; omega
  rw [hm]
  cases hy : y.msb
  · simp [BitVec.sshiftRight_eq_of_msb_false hy]
  · rw [BitVec.sshiftRight_eq_of_msb_true hy]
    simp only [ite_true]
    rw [show (0xffffffff#32) = BitVec.allOnes 32 from rfl, BitVec.xor_allOnes, BitVec.xor_allOnes,
      BitVec.ushiftRight_eq']

theorem lane_ashrrev_i32_eq (x y : BitVec 32) :
    lane_ashrrev_i32 x y = y.sshiftRight (x.toNat % 32) := by
  rw [← toNat_and31']
  unfold lane_ashrrev_i32 RjArith.Int.shiftLane32
  simp only
  exact ashr_sign_eq _ y

theorem mask_eq (w : Nat) :
    (1 : BitVec 32) <<< (BitVec.ofNat 32 w &&& (31 : BitVec 32)) - 1 =
      BitVec.ofNat 32 (2 ^ (w % 32) - 1) := by
  have h : ∀ j : Fin 32, (1 : BitVec 32) <<< j.val - 1 = BitVec.ofNat 32 (2 ^ j.val - 1) := by
    decide
  rw [BitVec.shiftLeft_eq', toNat_and31', BitVec.toNat_ofNat]
  have := h ⟨w % 2 ^ 32 % 32, Nat.mod_lt _ (by omega)⟩
  simp only at this
  rw [this, show w % 2 ^ 32 % 32 = w % 32 from by omega]

/-! ### The operations -/

/-- The operations of the two-source VALU instructions. -/
inductive BOp where
  /-- `v_xor_b32`. -/
  | xor
  /-- `v_subrev_nc_u32`: `src1 - src0`. -/
  | subrev
  /-- `v_add_nc_u32`. -/
  | add
  /-- `v_sub_nc_u32`: `src0 - src1`. -/
  | sub
  /-- `v_and_b32`. -/
  | and
  /-- `v_or_b32`. -/
  | or
  /-- `v_mul_lo_u32` (VOP3 only). -/
  | mulLo
  /-- `v_lshlrev_b32`: `src1 << (src0 & 31)`. -/
  | lshlrev
  /-- `v_lshrrev_b32`: `src1 >> (src0 & 31)`, logical. -/
  | lshrrev
  /-- `v_ashrrev_i32`: `src1 >> (src0 & 31)`, arithmetic. -/
  | ashrrev
  /-- `v_min_i32`. -/
  | minI
  /-- `v_max_i32`. -/
  | maxI
  /-- `v_min_u32`. -/
  | minU
  /-- `v_max_u32`. -/
  | maxU
  deriving DecidableEq, Repr

/-- A two-source VALU instruction: the operation and the encoding (`v3`: VOP3, `_e64`;
otherwise VOP2, `_e32`). -/
structure VBin where
  op : BOp
  v3 : Bool := false
  deriving DecidableEq, Repr

/-- `v_xor_b32_e32`. -/
abbrev VBin.xor : VBin := ⟨.xor, false⟩
/-- `v_subrev_nc_u32_e32`. -/
abbrev VBin.subrev : VBin := ⟨.subrev, false⟩

namespace BOp

/-- The lane function of the model. -/
def F : BOp → BitVec 32 → BitVec 32 → BitVec 32
  | .xor => (· ^^^ ·)
  | .subrev => lane_subrev_nc_u32
  | .add => addNc
  | .sub => lane_sub_nc_u32
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .mulLo => lane_mul_lo_u32
  | .lshlrev => lane_lshlrev_b32
  | .lshrrev => lane_lshrrev_b32
  | .ashrrev => lane_ashrrev_i32
  | .minI => lane_min_i32
  | .maxI => lane_max_i32
  | .minU => lane_min_u32
  | .maxU => lane_max_u32

/-- The `rj_arith` entry of the model. -/
def m : BOp → RjArith.Mirror
  | .xor => RjArith.Api.rj_arith_v_xor_b32_w32
  | .subrev => RjArith.Api.rj_arith_v_subrev_nc_u32_w32
  | .add => RjArith.Api.rj_arith_v_add_nc_u32_w32
  | .sub => RjArith.Api.rj_arith_v_sub_nc_u32_w32
  | .and => RjArith.Api.rj_arith_v_and_b32_w32
  | .or => RjArith.Api.rj_arith_v_or_b32_w32
  | .mulLo => RjArith.Api.rj_arith_v_mul_lo_u32_w32
  | .lshlrev => RjArith.Api.rj_arith_v_lshlrev_b32_w32
  | .lshrrev => RjArith.Api.rj_arith_v_lshrrev_b32_w32
  | .ashrrev => RjArith.Api.rj_arith_v_ashrrev_i32_w32
  | .minI => RjArith.Api.rj_arith_v_min_i32_w32
  | .maxI => RjArith.Api.rj_arith_v_max_i32_w32
  | .minU => RjArith.Api.rj_arith_v_min_u32_w32
  | .maxU => RjArith.Api.rj_arith_v_max_u32_w32

theorem mirror : ∀ op : BOp, MirrorB op.m op.F
  | .xor => mirrorB_xor
  | .subrev => mirrorB_subrev_nc_u32
  | .add => mirrorB_add
  | .sub => mirrorB_sub_nc_u32
  | .and => mirrorB_and
  | .or => mirrorB_or
  | .mulLo => mirrorB_mul_lo_u32
  | .lshlrev => mirrorB_lshlrev_b32
  | .lshrrev => mirrorB_lshrrev_b32
  | .ashrrev => mirrorB_ashrrev_i32
  | .minI => mirrorB_min_i32
  | .maxI => mirrorB_max_i32
  | .minU => mirrorB_min_u32
  | .maxU => mirrorB_max_u32

/-- A shift by the value of `a` (the instruction reads `a & 31`): a constant amount gives the
constant shift, a register amount the shift by the value modulo 32. -/
def shiftE (cK : LExpr → Nat → LExpr) (vK : LExpr → LExpr → LExpr) (a b : LExpr) : LExpr :=
  match a with
  | .const v => if v < 2 ^ 32 then cK b (v % 32) else vK b a
  | _ => vK b a

/-- The value as an `LExpr` of the sources' values. -/
def expr : BOp → LExpr → LExpr → Option LExpr
  | .xor, a, b => some (.ac .xor a b)
  | .subrev, a, b => some (.sub b a)
  | .add, a, b => some (.ac .add a b)
  | .sub, a, b => some (.sub a b)
  | .and, a, b => some (.ac .and a b)
  | .or, a, b => some (.ac .or a b)
  | .mulLo, a, b => some (.ac .mul a b)
  | .lshlrev, a, b => some (shiftE .shl .shlv a b)
  | .lshrrev, a, b => some (shiftE .lshr .lshrv a b)
  | .ashrrev, a, b => some (shiftE .ashr .ashrv a b)
  | .minI, a, b => some (.ac .smin a b)
  | .maxI, a, b => some (.ac .smax a b)
  | .minU, a, b => some (.ac .umin a b)
  | .maxU, a, b => some (.ac .umax a b)

theorem toNat_const_mod {v : Nat} (hv : v < 2 ^ 32) (ρ : Env) :
    ((LExpr.const v).eval ρ).toNat % 32 = v % 32 := by
  show (BitVec.ofNat 32 v).toNat % 32 = v % 32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

theorem shiftE_eval {cK : LExpr → Nat → LExpr} {vK : LExpr → LExpr → LExpr}
    {G : BitVec 32 → Nat → BitVec 32}
    (hc : ∀ b k ρ, (cK b k).eval ρ = G (b.eval ρ) k)
    (hv : ∀ b a ρ, (vK b a).eval ρ = G (b.eval ρ) ((a.eval ρ).toNat % 32)) (a b : LExpr) (ρ : Env) :
    (shiftE cK vK a b).eval ρ = G (b.eval ρ) ((a.eval ρ).toNat % 32) := by
  unfold shiftE
  split
  · rename_i v
    split
    · rename_i hv'
      rw [hc, toNat_const_mod hv' ρ]
    · exact hv _ _ _
  · exact hv _ _ _

/-- **The lane function of each two-source operation is its `LExpr`.** -/
theorem eval_expr {op : BOp} {a b e : LExpr} (h : op.expr a b = some e) (ρ : Env) :
    e.eval ρ = op.F (a.eval ρ) (b.eval ρ) := by
  cases op <;> simp only [expr, Option.some.injEq] at h <;> subst h
  · rfl
  · show _ - _ = _
    rw [F, lane_subrev_nc_u32_eq]
  · show _ + _ = _
    rw [F, addNc_eq]
  · show _ - _ = _
    rw [F, lane_sub_nc_u32_eq]
  · rfl
  · rfl
  · show _ * _ = _
    rw [F, lane_mul_lo_u32_eq]
  · rw [shiftE_eval (G := fun x k => x <<< k) (fun _ _ _ => rfl) (fun _ _ _ => rfl), F,
      lane_lshlrev_b32_eq, BitVec.shiftLeft_eq', toNat_and31']
  · rw [shiftE_eval (G := fun x k => x >>> k) (fun _ _ _ => rfl) (fun _ _ _ => rfl), F,
      lane_lshrrev_b32_eq, BitVec.ushiftRight_eq', toNat_and31']
  · rw [shiftE_eval (G := fun x k => x.sshiftRight k) (fun _ _ _ => rfl) (fun _ _ _ => rfl), F,
      lane_ashrrev_i32_eq]
  · show sminV _ _ = _
    rw [F, lane_min_i32_eq]
  · show smaxV _ _ = _
    rw [F, lane_max_i32_eq]
  · show uminV _ _ = _
    rw [F, lane_min_u32_eq]
  · show umaxV _ _ = _
    rw [F, lane_max_u32_eq]

end BOp

namespace VBin

/-- The decoder class. -/
def cls : VBin → Nat
  | ⟨.xor, false⟩ => 589
  | ⟨.xor, true⟩ => 750
  | ⟨.subrev, false⟩ => 599
  | ⟨.subrev, true⟩ => 755
  | ⟨.add, false⟩ => 597
  | ⟨.add, true⟩ => 753
  | ⟨.sub, false⟩ => 598
  | ⟨.sub, true⟩ => 754
  | ⟨.and, false⟩ => 587
  | ⟨.and, true⟩ => 748
  | ⟨.or, false⟩ => 588
  | ⟨.or, true⟩ => 749
  | ⟨.mulLo, _⟩ => 957
  | ⟨.lshlrev, false⟩ => 584
  | ⟨.lshlrev, true⟩ => 745
  | ⟨.lshrrev, false⟩ => 585
  | ⟨.lshrrev, true⟩ => 746
  | ⟨.ashrrev, false⟩ => 586
  | ⟨.ashrrev, true⟩ => 747
  | ⟨.minI, false⟩ => 577
  | ⟨.minI, true⟩ => 738
  | ⟨.maxI, false⟩ => 578
  | ⟨.maxI, true⟩ => 739
  | ⟨.minU, false⟩ => 579
  | ⟨.minU, true⟩ => 740
  | ⟨.maxU, false⟩ => 580
  | ⟨.maxU, true⟩ => 741

/-- The two-source instruction of a decoder class. -/
def ofCls : Nat → Option VBin
  | 589 => some ⟨.xor, false⟩
  | 750 => some ⟨.xor, true⟩
  | 599 => some ⟨.subrev, false⟩
  | 755 => some ⟨.subrev, true⟩
  | 597 => some ⟨.add, false⟩
  | 753 => some ⟨.add, true⟩
  | 598 => some ⟨.sub, false⟩
  | 754 => some ⟨.sub, true⟩
  | 587 => some ⟨.and, false⟩
  | 748 => some ⟨.and, true⟩
  | 588 => some ⟨.or, false⟩
  | 749 => some ⟨.or, true⟩
  | 957 => some ⟨.mulLo, true⟩
  | 584 => some ⟨.lshlrev, false⟩
  | 745 => some ⟨.lshlrev, true⟩
  | 585 => some ⟨.lshrrev, false⟩
  | 746 => some ⟨.lshrrev, true⟩
  | 586 => some ⟨.ashrrev, false⟩
  | 747 => some ⟨.ashrrev, true⟩
  | 577 => some ⟨.minI, false⟩
  | 738 => some ⟨.minI, true⟩
  | 578 => some ⟨.maxI, false⟩
  | 739 => some ⟨.maxI, true⟩
  | 579 => some ⟨.minU, false⟩
  | 740 => some ⟨.minU, true⟩
  | 580 => some ⟨.maxU, false⟩
  | 741 => some ⟨.maxU, true⟩
  | _ => none

/-- The classes of the two-source instructions. -/
def classes : List Nat :=
  [589, 750, 599, 755, 597, 753, 598, 754, 587, 748, 588, 749, 957, 584, 745, 585, 746, 586,
   747, 577, 738, 578, 739, 579, 740, 580, 741]

theorem ofCls_mem {c : Nat} {op : VBin} (h : ofCls c = some op) : c ∈ classes := by
  unfold ofCls at h; split at h <;> first | (cases h; decide) | cases h

/-- The lane function of the model. -/
abbrev F (op : VBin) : BitVec 32 → BitVec 32 → BitVec 32 := op.op.F

/-- The `rj_arith` entry of the model. -/
abbrev m (op : VBin) : RjArith.Mirror := op.op.m

theorem mirror (op : VBin) : MirrorB op.m op.F := op.op.mirror

/-- The value as an `LExpr` of the sources' values. -/
abbrev expr (op : VBin) : LExpr → LExpr → Option LExpr := op.op.expr

theorem eval_expr {op : VBin} {a b e : LExpr} (h : op.expr a b = some e) (ρ : Env) :
    e.eval ρ = op.F (a.eval ρ) (b.eval ρ) := BOp.eval_expr h ρ

end VBin

/-- The one-source VALU operations (VOP1 or VOP3 encoding). -/
inductive VUn where
  /-- `v_not_b32_e32`. -/
  | not
  /-- `v_not_b32_e64`. -/
  | not3
  /-- `v_mov_b32_e64`. -/
  | mov3
  deriving DecidableEq, Repr

namespace VUn

def cls : VUn → Nat
  | .not => 338
  | .not3 => 665
  | .mov3 => 619

def ofCls : Nat → Option VUn
  | 338 => some .not
  | 665 => some .not3
  | 619 => some .mov3
  | _ => none

def F : VUn → BitVec 32 → BitVec 32
  | .not | .not3 => lane_not_b32
  | .mov3 => id

def m : VUn → RjArith.Mirror
  | .not | .not3 => RjArith.Api.rj_arith_v_not_b32_w32
  | .mov3 => RjArith.Api.rj_arith_v_mov_b32_w32

theorem mirror : ∀ op : VUn, MirrorU op.m op.F
  | .not | .not3 => mirrorU_not_b32
  | .mov3 => mirrorU_mov

def expr : VUn → LExpr → LExpr
  | .not, a => .not a
  | .not3, a => .not a
  | .mov3, a => a

theorem eval_expr (op : VUn) (a : LExpr) (ρ : Env) : (op.expr a).eval ρ = op.F (a.eval ρ) := by
  cases op
  · show ~~~_ = _; rw [F, lane_not_b32_eq]
  · show ~~~_ = _; rw [F, lane_not_b32_eq]
  · rfl

end VUn

/-- The three-source VALU operations (VOP3 encodings). -/
inductive VTern where
  /-- `v_add3_u32`: `a + b + c`. -/
  | add3
  /-- `v_lshl_or_b32`: `(a << (b & 31)) | c`. -/
  | lshlOr
  /-- `v_mad_u32`: `a * b + c`. -/
  | mad
  /-- `v_or3_b32`. -/
  | or3
  /-- `v_xor3_b32`. -/
  | xor3
  /-- `v_and_or_b32`: `(a & b) | c`. -/
  | andOr
  /-- `v_lshl_add_u32`: `(a << (b & 31)) + c`. -/
  | lshlAdd
  /-- `v_add_lshl_u32`: `(a + b) << (c & 31)`. -/
  | addLshl
  /-- `v_bfe_u32`: `(a >> (b & 31)) & ((1 << (c & 31)) - 1)`. -/
  | bfeU
  /-- `v_minmax_u32`: `umax(umin(a, b), c)`. -/
  | minmaxU
  /-- `v_maxmin_u32`: `umin(umax(a, b), c)`. -/
  | maxminU
  /-- `v_minmax_i32`. -/
  | minmaxI
  /-- `v_maxmin_i32`. -/
  | maxminI
  /-- `v_med3_u32`. -/
  | med3U
  /-- `v_med3_i32`. -/
  | med3I
  /-- `v_bitop3_b32` with the truth table `t` (`bitop3:t`): bit `i` of the result is bit
  `4 * a_i + 2 * b_i + c_i` of `t`. -/
  | bitop3 (t : BitVec 8)
  deriving DecidableEq, Repr

namespace VTern

/-- The decoder class. -/
def cls : VTern → Nat
  | .add3 => 836
  | .lshlOr => 837
  | .mad => 810
  | .or3 => 839
  | .xor3 => 818
  | .andOr => 838
  | .lshlAdd => 824
  | .addLshl => 825
  | .bfeU => 776
  | .minmaxU => 850
  | .maxminU => 849
  | .minmaxI => 852
  | .maxminI => 851
  | .med3U => 790
  | .med3I => 789
  | .bitop3 _ => 809

/-- The operation of a decoder class without other fields (`v_bitop3_b32` needs its table:
`RjLLVM.Gen.Target.classify`). -/
def ofCls : Nat → Option VTern
  | 836 => some .add3
  | 837 => some .lshlOr
  | 810 => some .mad
  | 839 => some .or3
  | 818 => some .xor3
  | 838 => some .andOr
  | 824 => some .lshlAdd
  | 825 => some .addLshl
  | 776 => some .bfeU
  | 850 => some .minmaxU
  | 849 => some .maxminU
  | 852 => some .minmaxI
  | 851 => some .maxminI
  | 790 => some .med3U
  | 789 => some .med3I
  | _ => none

/-- The lane function of the model. -/
def F : VTern → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
  | .add3 => lane_add3_u32
  | .lshlOr => lane_lshl_or_b32
  | .mad => lane_mad_u32
  | .or3 => lane_or3_b32
  | .xor3 => lane_xor3_b32
  | .andOr => lane_and_or_b32
  | .lshlAdd => lane_lshl_add_u32
  | .addLshl => lane_add_lshl_u32
  | .bfeU => lane_bfe_u32
  | .minmaxU => lane_minmax_u32
  | .maxminU => lane_maxmin_u32
  | .minmaxI => lane_minmax_i32
  | .maxminI => lane_maxmin_i32
  | .med3U => lane_med3_u32
  | .med3I => lane_med3_i32
  | .bitop3 t => lane_bitop3_b32 (t.setWidth 64)

/-- The `rj_arith` entry of the model. -/
def m : VTern → RjArith.Mirror
  | .add3 => RjArith.Api.rj_arith_v_add3_u32_w32
  | .lshlOr => RjArith.Api.rj_arith_v_lshl_or_b32_w32
  | .mad => RjArith.Api.rj_arith_v_mad_u32_w32
  | .or3 => RjArith.Api.rj_arith_v_or3_b32_w32
  | .xor3 => RjArith.Api.rj_arith_v_xor3_b32_w32
  | .andOr => RjArith.Api.rj_arith_v_and_or_b32_w32
  | .lshlAdd => RjArith.Api.rj_arith_v_lshl_add_u32_w32
  | .addLshl => RjArith.Api.rj_arith_v_add_lshl_u32_w32
  | .bfeU => RjArith.Api.rj_arith_v_bfe_u32_w32
  | .minmaxU => RjArith.Api.rj_arith_v_minmax_u32_w32
  | .maxminU => RjArith.Api.rj_arith_v_maxmin_u32_w32
  | .minmaxI => RjArith.Api.rj_arith_v_minmax_i32_w32
  | .maxminI => RjArith.Api.rj_arith_v_maxmin_i32_w32
  | .med3U => RjArith.Api.rj_arith_v_med3_u32_w32
  | .med3I => RjArith.Api.rj_arith_v_med3_i32_w32
  | .bitop3 _ => RjArith.Api.rj_arith_v_bitop3_b32_w32

/-- The modifier word of the entry: the truth table of `v_bitop3_b32` (without CLAMP), zero for
the others. -/
def mv : VTern → BitVec 64
  | .bitop3 t => t.setWidth 64
  | _ => 0

theorem bitop3_mods (t : BitVec 8) :
    t.setWidth 64 &&& ~~~(RjArith.Int.bitop3TableMask ||| RjArith.aluClamp) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_not, BitVec.getLsbD_or,
    RjArith.Int.bitop3TableMask, RjArith.aluClamp]
  by_cases h8 : i < 8
  · have key : ∀ i < 8, (255#64).getLsbD i = true := by decide
    simp [key i h8]
  · simp [BitVec.getLsbD_of_ge t i (by omega)]

theorem bitop3_hi (t : BitVec 8) : t.setWidth 64 >>> 32 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  simp [BitVec.getLsbD_of_ge t (32 + i) (by omega)]

theorem mirror : ∀ op : VTern, MirrorT op.m op.mv op.F
  | .add3 => mirrorT_add3_u32
  | .lshlOr => mirrorT_lshl_or_b32
  | .mad => mirrorT_mad_u32
  | .or3 => mirrorT_or3_b32
  | .xor3 => mirrorT_xor3_b32
  | .andOr => mirrorT_and_or_b32
  | .lshlAdd => mirrorT_lshl_add_u32
  | .addLshl => mirrorT_add_lshl_u32
  | .bfeU => mirrorT_bfe_u32
  | .minmaxU => mirrorT_minmax_u32
  | .maxminU => mirrorT_maxmin_u32
  | .minmaxI => mirrorT_minmax_i32
  | .maxminI => mirrorT_maxmin_i32
  | .med3U => mirrorT_med3_u32
  | .med3I => mirrorT_med3_i32
  | .bitop3 t => mirrorT_bitop3_b32 _ (bitop3_mods t) (bitop3_hi t)

/-- The word of bit `i` of the truth table `t`: all ones or zero. -/
def tword (t : BitVec 8) (i : Nat) : LExpr := .const (if t.getLsbD i then 4294967295 else 0)

/-- `(m & y) | (~m & n)`. -/
def chooseE (m y n : LExpr) : LExpr := .ac .or (.ac .and m y) (.ac .and (.not m) n)

/-- `v_bitop3_b32` of the table `t` as an `LExpr`: the selections of
`RjArith.Int.truthTableWords` on `a`, then `b`, then `c`, with the table words as constants. -/
def bitop3E (t : BitVec 8) (a b c : LExpr) : LExpr :=
  chooseE a (chooseE b (chooseE c (tword t 7) (tword t 6)) (chooseE c (tword t 5) (tword t 4)))
    (chooseE b (chooseE c (tword t 3) (tword t 2)) (chooseE c (tword t 1) (tword t 0)))

theorem tableWord_eq (t : BitVec 8) (i : Nat) :
    (0 - ((t.setWidth 32 >>> i) &&& 1) : BitVec 32) =
      BitVec.ofNat 32 (if t.getLsbD i then 4294967295 else 0) := by
  have h1 : ((t.setWidth 32 >>> i) &&& 1 : BitVec 32) = if t.getLsbD i then 1 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    by_cases h0 : k = 0
    · subst h0
      cases h : t.getLsbD i
      · simp [h]
      · have := BitVec.lt_of_getLsbD h; simp [h]; omega
    · cases t.getLsbD i <;> simp [BitVec.getLsbD_one, h0]
  rw [h1]
  cases t.getLsbD i <;> decide

theorem eval_bitop3E (t : BitVec 8) (a b c : LExpr) (ρ : Env) :
    (bitop3E t a b c).eval ρ = lane_bitop3_b32 (t.setWidth 64) (a.eval ρ) (b.eval ρ) (c.eval ρ) := by
  rw [lane_bitop3_b32, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
  simp only [RjArith.Int.truthTableWords, RjArith.Int.tableWords, Vector.getElem_ofFn,
    tableWord_eq]
  rfl

/-- The value as an `LExpr` of the sources' values. A shift amount or a bit-field operand reads
its low 5 bits: a constant gives the constant form; `v_bfe_u32` needs constants. -/
def expr : VTern → LExpr → LExpr → LExpr → Option LExpr
  | .add3, a, b, c => some (.ac .add (.ac .add a b) c)
  | .lshlOr, a, b, c => some (.ac .or (BOp.shiftE .shl .shlv b a) c)
  | .mad, a, b, c => some (.ac .add (.ac .mul a b) c)
  | .or3, a, b, c => some (.ac .or (.ac .or a b) c)
  | .xor3, a, b, c => some (.ac .xor (.ac .xor a b) c)
  | .andOr, a, b, c => some (.ac .or (.ac .and a b) c)
  | .lshlAdd, a, b, c => some (.ac .add (BOp.shiftE .shl .shlv b a) c)
  | .addLshl, a, b, c => some (BOp.shiftE .shl .shlv c (.ac .add a b))
  | .bfeU, a, .const o, .const w =>
    if o < 2 ^ 32 ∧ w < 2 ^ 32 then some (.ac .and (.lshr a (o % 32)) (.const (2 ^ (w % 32) - 1)))
    else none
  | .bfeU, _, _, _ => none
  | .minmaxU, a, b, c => some (.ac .umax (.ac .umin a b) c)
  | .maxminU, a, b, c => some (.ac .umin (.ac .umax a b) c)
  | .minmaxI, a, b, c => some (.ac .smax (.ac .smin a b) c)
  | .maxminI, a, b, c => some (.ac .smin (.ac .smax a b) c)
  | .med3U, a, b, c => some (.ac .umax (.ac .umin (.ac .umax a b) c) (.ac .umin a b))
  | .med3I, a, b, c => some (.ac .smax (.ac .smin (.ac .smax a b) c) (.ac .smin a b))
  | .bitop3 t, a, b, c => some (bitop3E t a b c)

theorem toNat_and31 {v : Nat} (hv : v < 2 ^ 32) : (BitVec.ofNat 32 v &&& 31#32).toNat = v % 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem shl_eval (a b : LExpr) (ρ : Env) :
    (BOp.shiftE .shl .shlv b a).eval ρ = a.eval ρ <<< (b.eval ρ &&& 31) := by
  rw [BOp.shiftE_eval (G := fun x k => x <<< k) (fun _ _ _ => rfl) (fun _ _ _ => rfl),
    BitVec.shiftLeft_eq', toNat_and31']

/-- **The lane function of each three-source operation is its `LExpr`.** -/
theorem eval_expr {op : VTern} {a b c e : LExpr} (h : op.expr a b c = some e) (ρ : Env) :
    e.eval ρ = op.F (a.eval ρ) (b.eval ρ) (c.eval ρ) := by
  cases op
  · simp only [expr, Option.some.injEq] at h
    subst h
    show _ + _ + _ = _
    rw [F, lane_add3_u32_eq]
  · simp only [expr, Option.some.injEq] at h
    subst h
    show _ ||| _ = _
    rw [shl_eval, F, lane_lshl_or_b32_eq]
  · simp only [expr, Option.some.injEq] at h
    subst h
    show _ * _ + _ = _
    rw [F, lane_mad_u32_eq]
  · simp only [expr, Option.some.injEq] at h; subst h; rfl
  · simp only [expr, Option.some.injEq] at h; subst h; rfl
  · simp only [expr, Option.some.injEq] at h; subst h; rfl
  · simp only [expr, Option.some.injEq] at h
    subst h
    show _ + _ = _
    rw [shl_eval, F, lane_lshl_add_u32_eq]
  · simp only [expr, Option.some.injEq] at h
    subst h
    rw [shl_eval, F, lane_add_lshl_u32_eq]
    rfl
  · cases b with
    | const o =>
      cases c with
      | const w =>
        simp only [expr] at h
        split at h
        · rename_i hv
          simp only [Option.some.injEq] at h
          subst h
          show (a.eval ρ >>> (o % 32)) &&& BitVec.ofNat 32 (2 ^ (w % 32) - 1) = _
          rw [F, lane_bfe_u32_eq]
          show _ = (a.eval ρ >>> (BitVec.ofNat 32 o &&& (31 : BitVec 32))) &&&
            ((1 : BitVec 32) <<< (BitVec.ofNat 32 w &&& (31 : BitVec 32)) - 1)
          rw [mask_eq, BitVec.ushiftRight_eq', toNat_and31', BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hv.1]
        · cases h
      | _ => simp [expr] at h
    | _ => cases c <;> simp [expr] at h
  · simp only [expr, Option.some.injEq] at h; subst h
    show umaxV (uminV _ _) _ = _
    rw [F, lane_minmax_u32_eq]
  · simp only [expr, Option.some.injEq] at h; subst h
    show uminV (umaxV _ _) _ = _
    rw [F, lane_maxmin_u32_eq]
  · simp only [expr, Option.some.injEq] at h; subst h
    show smaxV (sminV _ _) _ = _
    rw [F, lane_minmax_i32_eq]
  · simp only [expr, Option.some.injEq] at h; subst h
    show sminV (smaxV _ _) _ = _
    rw [F, lane_maxmin_i32_eq]
  · simp only [expr, Option.some.injEq] at h; subst h
    show umaxV (uminV (umaxV _ _) _) (uminV _ _) = _
    rw [F, lane_med3_u32_eq]
  · simp only [expr, Option.some.injEq] at h; subst h
    show smaxV (sminV (smaxV _ _) _) (sminV _ _) = _
    rw [F, lane_med3_i32_eq]
  · simp only [expr, Option.some.injEq] at h; subst h
    rw [F, eval_bitop3E]

end VTern

/-! ## The SALU operations -/

/-- The 32-bit SALU operations of shapes `s1`, `s1c`, `s2`, `s2c`
(`RjIsa.Logic.Cdna5.Auto.Salu`): the value into `sD`, and SCC when the shape writes it
(`SShape.hasScc`). The straight-line class reads no SCC: every operation here computes its value
from `a` and `b` alone (`K_indep`). -/
inductive SOp where
  /-- `s_mov_b32 sD, a`. -/
  | mov
  /-- `s_mul_i32 sD, a, b`. -/
  | mul
  /-- `s_add_co_u32` (`s_add_u32`): `a + b`, SCC the carry. -/
  | addU
  /-- `s_add_co_i32` (`s_add_i32`): `a + b`, SCC the signed overflow. -/
  | addI
  /-- `s_sub_co_u32` (`s_sub_u32`): `a - b`, SCC the borrow. -/
  | subU
  /-- `s_sub_co_i32` (`s_sub_i32`): `a - b`, SCC the signed overflow. -/
  | subI
  /-- `s_and_b32`. -/
  | and
  /-- `s_or_b32`. -/
  | or
  /-- `s_xor_b32`. -/
  | xor
  /-- `s_nand_b32`: `~(a & b)`. -/
  | nand
  /-- `s_nor_b32`: `~(a | b)`. -/
  | nor
  /-- `s_xnor_b32`: `~(a ^ b)`. -/
  | xnor
  /-- `s_and_not1_b32` (`s_andn2_b32`): `a & ~b`. -/
  | andn1
  /-- `s_or_not1_b32` (`s_orn2_b32`): `a | ~b`. -/
  | orn1
  /-- `s_not_b32 sD, a`. -/
  | not
  /-- `s_abs_i32 sD, a`. -/
  | abs
  /-- `s_lshl_b32`: `a << (b & 31)`. -/
  | lshl
  /-- `s_lshr_b32`: `a >> (b & 31)`, logical. -/
  | lshr
  /-- `s_ashr_i32`: `a >> (b & 31)`, arithmetic. -/
  | ashr
  /-- `s_bfe_u32`: the unsigned field of `a` at offset `b[4:0]`, width `b[22:16]`. -/
  | bfeU
  /-- `s_bfe_i32`: the signed field. -/
  | bfeI
  /-- `s_min_i32`. -/
  | minI
  /-- `s_max_i32`. -/
  | maxI
  /-- `s_min_u32`. -/
  | minU
  /-- `s_max_u32`. -/
  | maxU
  /-- `s_lshl1_add_u32`: `(a << 1) + b`. -/
  | lshl1Add
  /-- `s_lshl2_add_u32`. -/
  | lshl2Add
  /-- `s_lshl3_add_u32`. -/
  | lshl3Add
  /-- `s_lshl4_add_u32`. -/
  | lshl4Add
  deriving DecidableEq, Repr

namespace SOp

def cls : SOp → Nat
  | .mov => 1
  | .mul => 232
  | .addU => 189
  | .subU => 190
  | .addI => 191
  | .subI => 192
  | .lshl => 196
  | .lshr => 198
  | .ashr => 200
  | .lshl1Add => 202
  | .lshl2Add => 203
  | .lshl3Add => 204
  | .lshl4Add => 205
  | .minI => 206
  | .minU => 207
  | .maxI => 208
  | .maxU => 209
  | .and => 210
  | .or => 212
  | .xor => 214
  | .nand => 216
  | .nor => 218
  | .xnor => 220
  | .andn1 => 222
  | .orn1 => 224
  | .bfeU => 226
  | .bfeI => 227
  | .not => 30
  | .abs => 21

def ofCls : Nat → Option SOp
  | 1 => some .mov
  | 232 => some .mul
  | 189 => some .addU
  | 190 => some .subU
  | 191 => some .addI
  | 192 => some .subI
  | 196 => some .lshl
  | 198 => some .lshr
  | 200 => some .ashr
  | 202 => some .lshl1Add
  | 203 => some .lshl2Add
  | 204 => some .lshl3Add
  | 205 => some .lshl4Add
  | 206 => some .minI
  | 207 => some .minU
  | 208 => some .maxI
  | 209 => some .maxU
  | 210 => some .and
  | 212 => some .or
  | 214 => some .xor
  | 216 => some .nand
  | 218 => some .nor
  | 220 => some .xnor
  | 222 => some .andn1
  | 224 => some .orn1
  | 226 => some .bfeU
  | 227 => some .bfeI
  | 30 => some .not
  | 21 => some .abs
  | _ => none

/-- The decoder classes of the operations (`ofCls`). -/
def classes : List Nat :=
  [1, 232, 189, 190, 191, 192, 196, 198, 200, 202, 203, 204, 205, 206, 207, 208, 209, 210, 212,
   214, 216, 218, 220, 222, 224, 226, 227, 30, 21]

theorem ofCls_cls : ∀ op : SOp, ofCls op.cls = some op := by
  intro op; cases op <;> rfl

def sh : SOp → SShape
  | .mov => .s1
  | .mul => .s2
  | .not | .abs => .s1c
  | _ => .s2c

def m : SOp → RjArith.Mirror
  | .mov => RjArith.Api.rj_arith_s_mov_b32
  | .mul => RjArith.Api.rj_arith_s_mul_i32
  | .addU => RjArith.Api.rj_arith_s_add_co_u32
  | .addI => RjArith.Api.rj_arith_s_add_co_i32
  | .subU => RjArith.Api.rj_arith_s_sub_co_u32
  | .subI => RjArith.Api.rj_arith_s_sub_co_i32
  | .and => RjArith.Api.rj_arith_s_and_b32
  | .or => RjArith.Api.rj_arith_s_or_b32
  | .xor => RjArith.Api.rj_arith_s_xor_b32
  | .nand => RjArith.Api.rj_arith_s_nand_b32
  | .nor => RjArith.Api.rj_arith_s_nor_b32
  | .xnor => RjArith.Api.rj_arith_s_xnor_b32
  | .andn1 => RjArith.Api.rj_arith_s_and_not1_b32
  | .orn1 => RjArith.Api.rj_arith_s_or_not1_b32
  | .not => RjArith.Api.rj_arith_s_not_b32
  | .abs => RjArith.Api.rj_arith_s_abs_i32
  | .lshl => RjArith.Api.rj_arith_s_lshl_b32
  | .lshr => RjArith.Api.rj_arith_s_lshr_b32
  | .ashr => RjArith.Api.rj_arith_s_ashr_i32
  | .bfeU => RjArith.Api.rj_arith_s_bfe_u32
  | .bfeI => RjArith.Api.rj_arith_s_bfe_i32
  | .minI => RjArith.Api.rj_arith_s_min_i32
  | .maxI => RjArith.Api.rj_arith_s_max_i32
  | .minU => RjArith.Api.rj_arith_s_min_u32
  | .maxU => RjArith.Api.rj_arith_s_max_u32
  | .lshl1Add => RjArith.Api.rj_arith_s_lshl1_add_u32
  | .lshl2Add => RjArith.Api.rj_arith_s_lshl2_add_u32
  | .lshl3Add => RjArith.Api.rj_arith_s_lshl3_add_u32
  | .lshl4Add => RjArith.Api.rj_arith_s_lshl4_add_u32

/-- The result (`.1`) and SCC word (`.2`; not written by the shapes `s1`, `s2`) of the entry. -/
def K : SOp → BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32
  | .mov => fun a _ _ => (RjArith.Scalar.mov a, 0)
  | .mul => fun a b _ => (RjArith.Scalar.mulI32 a b, 0)
  | .addU => fun a b _ => RjArith.Scalar.addCoU32 a b
  | .addI => fun a b _ => RjArith.Scalar.addCoI32 a b
  | .subU => fun a b _ => RjArith.Scalar.subCoU32 a b
  | .subI => fun a b _ => RjArith.Scalar.subCoI32 a b
  | .and => fun a b _ => RjArith.Scalar.andB a b
  | .or => fun a b _ => RjArith.Scalar.orB a b
  | .xor => fun a b _ => RjArith.Scalar.xorB a b
  | .nand => fun a b _ => RjArith.Scalar.nandB a b
  | .nor => fun a b _ => RjArith.Scalar.norB a b
  | .xnor => fun a b _ => RjArith.Scalar.xnorB a b
  | .andn1 => fun a b _ => RjArith.Scalar.andNot1B a b
  | .orn1 => fun a b _ => RjArith.Scalar.orNot1B a b
  | .not => fun a _ _ => RjArith.Scalar.notB a
  | .abs => fun a _ _ => RjArith.Scalar.absI32 a
  | .lshl => fun a b _ => RjArith.Scalar.lshl a b
  | .lshr => fun a b _ => RjArith.Scalar.lshr a b
  | .ashr => fun a b _ => RjArith.Scalar.ashr a b
  | .bfeU => fun a b _ => RjArith.Scalar.bfeU a b
  | .bfeI => fun a b _ => RjArith.Scalar.bfeI a b
  | .minI => fun a b _ => RjArith.Scalar.minI32 a b
  | .maxI => fun a b _ => RjArith.Scalar.maxI32 a b
  | .minU => fun a b _ => RjArith.Scalar.minU32 a b
  | .maxU => fun a b _ => RjArith.Scalar.maxU32 a b
  | .lshl1Add => fun a b _ => RjArith.Scalar.lshlAdd 1 a b
  | .lshl2Add => fun a b _ => RjArith.Scalar.lshlAdd 2 a b
  | .lshl3Add => fun a b _ => RjArith.Scalar.lshlAdd 3 a b
  | .lshl4Add => fun a b _ => RjArith.Scalar.lshlAdd 4 a b

theorem mirror : ∀ op : SOp, MirrorS op.sh op.m op.K
  | .mov => mirrorS_s_mov_b32
  | .mul => mirrorS_s_mul_i32
  | .addU => mirrorS_s_add_co_u32
  | .addI => mirrorS_s_add_co_i32
  | .subU => mirrorS_s_sub_co_u32
  | .subI => mirrorS_s_sub_co_i32
  | .and => mirrorS_s_and_b32
  | .or => mirrorS_s_or_b32
  | .xor => mirrorS_s_xor_b32
  | .nand => mirrorS_s_nand_b32
  | .nor => mirrorS_s_nor_b32
  | .xnor => mirrorS_s_xnor_b32
  | .andn1 => mirrorS_s_and_not1_b32
  | .orn1 => mirrorS_s_or_not1_b32
  | .not => mirrorS_s_not_b32
  | .abs => mirrorS_s_abs_i32
  | .lshl => mirrorS_s_lshl_b32
  | .lshr => mirrorS_s_lshr_b32
  | .ashr => mirrorS_s_ashr_i32
  | .bfeU => mirrorS_s_bfe_u32
  | .bfeI => mirrorS_s_bfe_i32
  | .minI => mirrorS_s_min_i32
  | .maxI => mirrorS_s_max_i32
  | .minU => mirrorS_s_min_u32
  | .maxU => mirrorS_s_max_u32
  | .lshl1Add => mirrorS_s_lshl1_add_u32
  | .lshl2Add => mirrorS_s_lshl2_add_u32
  | .lshl3Add => mirrorS_s_lshl3_add_u32
  | .lshl4Add => mirrorS_s_lshl4_add_u32

theorem hasD (op : SOp) : op.sh.hasD = true := by cases op <;> rfl

/-- **No operation reads SCC**: the result and the SCC word do not depend on the input SCC. -/
theorem K_indep (op : SOp) (a b : BitVec 32) (c c' : Bool) : op.K a b c = op.K a b c' := by
  cases op <;> rfl

/-- The value of `s_bfe_u32 a, v` for the constant `v` (`bfeW`, `extract_u`): 0 for an empty
field, the shift alone for a field that reaches bit 31, the mask alone at offset 0. -/
def bfeUE (a : LExpr) (v : Nat) : LExpr :=
  let o := v % 32
  let w := bfeW v
  if w = 0 then .const 0
  else if o + w = 32 then (if o = 0 then a else .lshr a o)
  else if o = 0 then .ac .and a (.const (2 ^ w - 1))
  else .ac .and (.lshr a o) (.const (2 ^ w - 1))

/-- The value of `s_bfe_i32 a, v` for the constant `v` (`extract_i`): the field moved to the
top, then shifted back arithmetically. -/
def bfeIE (a : LExpr) (v : Nat) : LExpr :=
  let o := v % 32
  let w := bfeW v
  let s := 32 - o - w
  let inner := if s = 0 then a else .shl a s
  if w = 0 then .const 0
  else if w = 32 then inner
  else .ashr inner (32 - w)

/-- The value of `s_and_not1_b32 a, b`: `a & ~b`, or `(a & b) ^ a` when `a` is a constant, the
form InstCombine gives to `and (xor b, -1), C`. -/
def andn1E (a b : LExpr) : LExpr :=
  match a with
  | .const c => .ac .xor (.ac .and (.const c) b) (.const c)
  | a => .ac .and a (.not b)

/-- The value as an `LExpr` of the sources' values; `none` for a bit-field extract whose field
operand is not a constant. -/
def expr : SOp → LExpr → LExpr → Option LExpr
  | .mov, a, _ => some a
  | .mul, a, b => some (.ac .mul a b)
  | .addU, a, b | .addI, a, b => some (.ac .add a b)
  | .subU, a, b | .subI, a, b => some (.sub a b)
  | .and, a, b => some (.ac .and a b)
  | .or, a, b => some (.ac .or a b)
  | .xor, a, b => some (.ac .xor a b)
  | .nand, a, b => some (.not (.ac .and a b))
  | .nor, a, b => some (.not (.ac .or a b))
  | .xnor, a, b => some (.not (.ac .xor a b))
  | .andn1, a, b => some (andn1E a b)
  | .orn1, a, b => some (.ac .or a (.not b))
  | .not, a, _ => some (.not a)
  | .abs, a, _ => some (.ac .smax (.sub (.const 0) a) a)
  | .lshl, a, b => some (BOp.shiftE .shl .shlv b a)
  | .lshr, a, b => some (BOp.shiftE .lshr .lshrv b a)
  | .ashr, a, b => some (BOp.shiftE .ashr .ashrv b a)
  | .bfeU, a, .const v => if v < 2 ^ 32 then some (bfeUE a v) else none
  | .bfeI, a, .const v => if v < 2 ^ 32 then some (bfeIE a v) else none
  | .bfeU, _, _ | .bfeI, _, _ => none
  | .minI, a, b => some (.ac .smin a b)
  | .maxI, a, b => some (.ac .smax a b)
  | .minU, a, b => some (.ac .umin a b)
  | .maxU, a, b => some (.ac .umax a b)
  | .lshl1Add, a, b => some (.ac .add (.shl a 1) b)
  | .lshl2Add, a, b => some (.ac .add (.shl a 2) b)
  | .lshl3Add, a, b => some (.ac .add (.shl a 3) b)
  | .lshl4Add, a, b => some (.ac .add (.shl a 4) b)

theorem ite_ult_umin (x y : BitVec 32) : (if x.ult y then x else y) = uminV x y := by
  unfold uminV
  simp only [BitVec.ult, BitVec.le_def, decide_eq_true_eq]
  split <;> split <;> first | rfl | (exact BitVec.eq_of_toNat_eq (by omega)) | omega

theorem ite_ult_umax (x y : BitVec 32) : (if y.ult x then x else y) = umaxV x y := by
  unfold umaxV
  simp only [BitVec.ult, BitVec.le_def, decide_eq_true_eq]
  split <;> split <;> first | rfl | (exact BitVec.eq_of_toNat_eq (by omega)) | omega

theorem bfeUE_eval (a : LExpr) {v : Nat} (hv : v < 2 ^ 32) (ρ : Env) :
    (bfeUE a v).eval ρ = RjArith.Scalar.extract false (a.eval ρ) (BitVec.ofNat 32 v) := by
  rw [extract_u _ hv]
  unfold bfeUE
  simp only
  by_cases h0 : bfeW v = 0
  · simp only [h0, ↓reduceIte]; rfl
  · simp only [h0, ↓reduceIte]
    by_cases h32 : v % 32 + bfeW v = 32
    · simp only [h32, ↓reduceIte]
      rw [lshr_mask_top _ _ _ h32]
      by_cases ho : v % 32 = 0
      · simp only [ho, ↓reduceIte]; simp
      · simp only [ho, ↓reduceIte]; rfl
    · simp only [h32, ↓reduceIte]
      by_cases ho : v % 32 = 0
      · simp only [ho, ↓reduceIte, BitVec.ushiftRight_zero]; rfl
      · simp only [ho, ↓reduceIte]; rfl

theorem bfeIE_eval (a : LExpr) {v : Nat} (hv : v < 2 ^ 32) (ρ : Env) :
    (bfeIE a v).eval ρ = RjArith.Scalar.extract true (a.eval ρ) (BitVec.ofNat 32 v) := by
  rw [extract_i _ hv]
  unfold bfeIE
  simp only
  have hin : (if 32 - v % 32 - bfeW v = 0 then a else .shl a (32 - v % 32 - bfeW v)).eval ρ =
      a.eval ρ <<< (32 - v % 32 - bfeW v) := by
    split
    · rename_i h; rw [h]; simp
    · rfl
  by_cases h0 : bfeW v = 0
  · simp only [h0, ↓reduceIte]; rfl
  · simp only [h0, ↓reduceIte]
    by_cases h32 : bfeW v = 32
    · simp only [h32, ↓reduceIte]
      rw [h32] at hin; rw [hin]; simp
    · simp only [h32, ↓reduceIte]
      show (LExpr.eval ρ _).sshiftRight _ = _
      rw [hin]

theorem and_xor_self (x y : BitVec 32) : (x &&& y) ^^^ x = x &&& ~~~y := by
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> rfl

theorem andn1E_eval (a b : LExpr) (ρ : Env) :
    (andn1E a b).eval ρ = a.eval ρ &&& ~~~(b.eval ρ) := by
  unfold andn1E
  split
  · exact and_xor_self _ _
  · rfl

/-- **The result of each SALU operation is its `LExpr`.** -/
theorem eval_expr {op : SOp} {a b e : LExpr} (h : op.expr a b = some e) (ρ : Env) (c : Bool) :
    e.eval ρ = (op.K (a.eval ρ) (b.eval ρ) c).1 := by
  cases op
  case bfeU =>
    cases b with
    | const v =>
      simp only [expr] at h
      split at h
      · rename_i hv
        simp only [Option.some.injEq] at h
        subst h
        rw [bfeUE_eval a hv]
        rfl
      · cases h
    | _ => simp [expr] at h
  case bfeI =>
    cases b with
    | const v =>
      simp only [expr] at h
      split at h
      · rename_i hv
        simp only [Option.some.injEq] at h
        subst h
        rw [bfeIE_eval a hv]
        rfl
      · cases h
    | _ => simp [expr] at h
  all_goals simp only [expr, Option.some.injEq] at h; subst h
  case mov | mul | addI | subU | subI | and | or | xor | nand | nor | xnor | orn1 | not =>
    rfl
  case andn1 =>
    rw [andn1E_eval]; rfl
  case addU =>
    show _ = (RjArith.Scalar.addCoU32 _ _).1
    rw [addCoU32_fst]; rfl
  case abs =>
    show smaxV _ _ = _
    rw [K, absI32_fst]; rfl
  case lshl =>
    rw [BOp.shiftE_eval (G := fun x k => x <<< k) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
    show _ = (RjArith.Scalar.lshl _ _).1
    rw [lshl_fst]
  case lshr =>
    rw [BOp.shiftE_eval (G := fun x k => x >>> k) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
    show _ = (RjArith.Scalar.lshr _ _).1
    rw [lshr_fst]
  case ashr =>
    rw [BOp.shiftE_eval (G := fun x k => x.sshiftRight k) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
    show _ = (RjArith.Scalar.ashr _ _).1
    rw [ashr_fst]
  case minI =>
    show sminV _ _ = (if _ then _ else _)
    unfold sminV sbias
    rw [← ite_ult_umin, apply_ite (· ^^^ 0x80000000#32), xor_bias2, xor_bias2]
    rfl
  case maxI =>
    show smaxV _ _ = (if _ then _ else _)
    unfold smaxV sbias
    rw [← ite_ult_umax, apply_ite (· ^^^ 0x80000000#32), xor_bias2, xor_bias2]
    rfl
  case minU =>
    show uminV _ _ = (if _ then _ else _)
    rw [← ite_ult_umin]
  case maxU =>
    show umaxV _ _ = (if _ then _ else _)
    rw [← ite_ult_umax]
  case lshl1Add | lshl2Add | lshl3Add | lshl4Add =>
    show _ = (RjArith.Scalar.lshlAdd _ _ _).1
    rw [lshlAdd_fst]; rfl

end SOp

/-! ## The slots of a VOPD pair -/

/-- The operation of one slot of a VOPD pair (`v_dual_*`, class 0): the integer slots with a
32-bit VGPR destination that `RjLLVM.Gen.Target.Dual` takes (`Auto.Vopd` of lean-rj-isa). -/
inductive DOp where
  /-- `v_dual_mov_b32`: `src0` (the slot reads no `src1`). -/
  | mov
  /-- `v_dual_add_nc_u32`. -/
  | add
  /-- `v_dual_sub_nc_u32`: `src0 - src1`. -/
  | sub
  /-- `v_dual_lshlrev_b32`: `src1 << (src0 & 31)`. -/
  | lshlrev
  /-- `v_dual_lshrrev_b32`. -/
  | lshrrev
  /-- `v_dual_ashrrev_i32`. -/
  | ashrrev
  /-- `v_dual_max_i32`. -/
  | maxI
  /-- `v_dual_min_i32`. -/
  | minI
  /-- `v_dual_bitop2_b32` with the truth table `t` (`bitop3:t`, VOPD3): bit `i` of the result is
  bit `4 * a_i + 2 * b_i` of `t` (`V_BITOP3_B32` with a zero third source). -/
  | bitop2 (t : BitVec 8)
  deriving DecidableEq, Repr

namespace DOp

/-- The slot opcode (`kVopd*`, `RjIsa.Glue.Cdna5.Vopd`). -/
def code : DOp → Nat
  | .mov => 8
  | .add => 16
  | .lshlrev => 17
  | .bitop2 _ => 18
  | .sub => 20
  | .lshrrev => 21
  | .ashrrev => 22
  | .maxI => 23
  | .minI => 24

/-- The lane function of the model (`Auto.Vopd`: `movL`, the VINT lane functions, `bitop2L`). -/
def F : DOp → BitVec 32 → BitVec 32 → BitVec 32
  | .mov => movL
  | .add => addNc
  | .sub => lane_sub_nc_u32
  | .lshlrev => lane_lshlrev_b32
  | .lshrrev => lane_lshrrev_b32
  | .ashrrev => lane_ashrrev_i32
  | .maxI => lane_max_i32
  | .minI => lane_min_i32
  | .bitop2 t => bitop2L (t.setWidth 64)

/-- `bop2 v11 v10 v01 v00` (`RjIsa.Logic.Cdna5.Auto.bop2`) as an `LExpr`. -/
def bop2E : Bool → Bool → Bool → Bool → LExpr → LExpr → LExpr
  | false, false, false, false, _, _ => .const 0
  | false, false, false, true, a, b => .not (.ac .or a b)
  | false, false, true, false, a, b => .ac .and (.not a) b
  | false, false, true, true, a, _ => .not a
  | false, true, false, false, a, b => .ac .and a (.not b)
  | false, true, false, true, _, b => .not b
  | false, true, true, false, a, b => .ac .xor a b
  | false, true, true, true, a, b => .not (.ac .and a b)
  | true, false, false, false, a, b => .ac .and a b
  | true, false, false, true, a, b => .not (.ac .xor a b)
  | true, false, true, false, _, b => b
  | true, false, true, true, a, b => .ac .or (.not a) b
  | true, true, false, false, a, _ => a
  | true, true, false, true, a, b => .ac .or a (.not b)
  | true, true, true, false, a, b => .ac .or a b
  | true, true, true, true, _, _ => .const 4294967295

theorem eval_bop2E (v11 v10 v01 v00 : Bool) (a b : LExpr) (ρ : Env) :
    (bop2E v11 v10 v01 v00 a b).eval ρ = bop2 v11 v10 v01 v00 (a.eval ρ) (b.eval ρ) := by
  cases v11 <;> cases v10 <;> cases v01 <;> cases v00 <;> rfl

/-- The value as an `LExpr` of the sources' values (`BOp.expr` for the operations of the same
lane function). -/
def expr : DOp → LExpr → LExpr → Option LExpr
  | .mov, a, _ => some a
  | .add, a, b => BOp.add.expr a b
  | .sub, a, b => BOp.sub.expr a b
  | .lshlrev, a, b => BOp.lshlrev.expr a b
  | .lshrrev, a, b => BOp.lshrrev.expr a b
  | .ashrrev, a, b => BOp.ashrrev.expr a b
  | .maxI, a, b => BOp.maxI.expr a b
  | .minI, a, b => BOp.minI.expr a b
  | .bitop2 t, a, b => some (bop2E (t.getLsbD 6) (t.getLsbD 4) (t.getLsbD 2) (t.getLsbD 0) a b)

/-- **The lane function of each slot operation is its `LExpr`.** -/
theorem eval_expr {op : DOp} {a b e : LExpr} (h : op.expr a b = some e) (ρ : Env) :
    e.eval ρ = op.F (a.eval ρ) (b.eval ρ) := by
  cases op with
  | mov => simp only [expr, Option.some.injEq] at h; subst h; rfl
  | add => exact BOp.eval_expr (op := .add) h ρ
  | sub => exact BOp.eval_expr (op := .sub) h ρ
  | lshlrev => exact BOp.eval_expr (op := .lshlrev) h ρ
  | lshrrev => exact BOp.eval_expr (op := .lshrrev) h ρ
  | ashrrev => exact BOp.eval_expr (op := .ashrrev) h ρ
  | maxI => exact BOp.eval_expr (op := .maxI) h ρ
  | minI => exact BOp.eval_expr (op := .minI) h ρ
  | bitop2 t =>
    simp only [expr, Option.some.injEq] at h
    subst h
    rw [eval_bop2E, F, bitop2L, lane_bitop3_b32_c0]
    simp only [BitVec.getLsbD_setWidth]
    rfl

end DOp

/-! ## The ALU operations with at most two sources -/

/-- The operation of `TI.vbin`: a two-source VALU operation into `vD`, a one-source VALU
operation into `vD` (the second source is not read), or a SALU operation into `sD` (and SCC
when its shape writes it). -/
inductive VOp where
  | bin (o : VBin)
  | un (o : VUn)
  | s (o : SOp)
  /-- A VOPD pair (class 0): slot X is `x` into `vD` from `a`, `c` (the fields of `TI.vbin`),
  slot Y is `y` into `vDY` from `aY`, `cY`. Both slots read their sources before either writes
  (`Dual.wDual`). -/
  | dual (x y : DOp) (DY : Nat) (aY cY : SrcK)
  deriving DecidableEq, Repr

/-- `v_xor_b32_e32`. -/
abbrev VOp.xor : VOp := .bin VBin.xor
/-- `v_subrev_nc_u32_e32`. -/
abbrev VOp.subrev : VOp := .bin VBin.subrev

/-- The writes of the operation into register `D` from the sources `a`, `c`. -/
def VOp.W (D : Nat) (a c : SrcK) : VOp → WaveState cfg → List Operand.Write
  | .bin o => wBinary D o.F a c
  | .un o => wUnary D o.F a
  | .s o => wSalu (some D) o.sh.hasScc o.K a c
  | .dual x y DY aY cY => Dual.wDual D x.F a c DY y.F aY cY

/-! ## The instructions -/

/-- An instruction of the body, with the decoded fields the proofs use. -/
inductive TI where
  /-- `s_load` (class `cls`, `n` words) of `cnt` dwords into `s[D ..]` from `s[S:S+1] + off`. -/
  | sload (cls n D cnt S off : Nat)
  /-- `s_wait_*` (class `cls`) with the immediate `imm`: installs `waitTarget cls imm`. -/
  | wait (cls n imm : Nat)
  /-- An instruction without writes or wait target (class `cls`). -/
  | nop (cls n : Nat)
  /-- `s_mov_b64 s[D:D+1], s[S:S+1]`. -/
  | smov (D S : Nat)
  /-- `v_mov_b32_e32 vD, a`. -/
  | vmov (n D : Nat) (a : SrcK)
  /-- An ALU operation with at most two sources (`VOp`): VALU into `vD`, or SALU into `sD`. -/
  | vbin (op : VOp) (n D : Nat) (a b : SrcK)
  /-- A three-source VALU operation into `vD`. -/
  | vtern (op : VTern) (n D : Nat) (a b c : SrcK)
  /-- `global_load_b32 vD, vV, s[S:S+1] scale_offset`. -/
  | lload (n D S V : Nat)
  /-- `global_store_b32 vV, vR, s[S:S+1] scale_offset`. -/
  | lstore (n S V R : Nat)
  /-- `buffer_load_b32 vD, vV, s[R:R+3], null offen offset:c`. -/
  | bload (n D V R c : Nat)
  /-- `buffer_store_b32 vS, vV, s[R:R+3], null offen offset:c`. -/
  | bstore (n V R S c : Nat)
  deriving DecidableEq, Repr

/-- The size in words. -/
def TI.size : TI → Nat
  | .sload _ n .. => n
  | .wait _ n _ => n
  | .nop _ n => n
  | .smov .. => 1
  | .vmov n .. => n
  | .vbin _ n .. => n
  | .vtern _ n .. => n
  | .lload n .. => n
  | .lstore n .. => n
  | .bload n .. => n
  | .bstore n .. => n

/-- The writes of `s_mov_b64 s[D:D+1], s[S:S+1]`. -/
def movW (D S : Nat) (s : WaveState cfg) : List Operand.Write :=
  [.word (.sgpr D) (s.readCell (.sgpr S)), .word (.sgpr (D + 1)) (s.readCell (.sgpr (S + 1)))]

/-- The wait target of `s_wait_*` (class `cls`, immediate `imm`). -/
abbrev waitT (cls imm : Nat) : WaitTarget := Glue.Cdna5.ScalarCtrl.waitTarget cls imm

/-- **The fact of an instruction**: its step at word `k` of `code` at `b`, in the form the
run-invariant steps of `RjIsa.Logic.Cdna5.Lift.LaneLoad` take. -/
def TI.Ok (b : BitVec 64) (code : Array (BitVec 32)) (k : Nat) : TI → Prop
  | .sload _ n D cnt S off => LoadOk b code k n D cnt (sA S (off : Int))
  | .wait cls n imm => InstOkW b code k n wNone (some (waitT cls imm))
  | .nop _ n => InstOkW b code k n wNone none
  | .smov D S => InstOkW b code k 1 (movW D S) none
  | .vmov n D a => InstOkW b code k n (wUnary D id a) none
  | .vbin op n D a c => InstOkW b code k n (op.W D a c) none
  | .vtern op n D a c e => InstOkW b code k n (wTernary D op.F a c e) none
  | .lload n D S V => LLoadAt b code k n D S V 4 0
  | .lstore n S V R => LStoreAt b code k n 1 S V R 4 0
  | .bload n D V R c => Buf.BLoadAt b code k n D V R c
  | .bstore n V R S c => Buf.BStoreAt b code k n V R S c

/-- The facts of a list of instructions from word `k`, ending at the code's end. -/
inductive BodyFacts (b : BitVec 64) (code : Array (BitVec 32)) : Nat → List TI → Prop
  | nil : BodyFacts b code code.size []
  | cons {k : Nat} {i : TI} {P : List TI} :
    TI.Ok b code k i → BodyFacts b code (k + i.size) P → BodyFacts b code k (i :: P)

/-! ## The steps -/

/-- The wave after the instruction. -/
def TI.wave : TI → WaveState cfg → Bytes → WaveState cfg
  | .sload _ n D cnt S off, s, M => issuePost s (loadW M D cnt (sA S (off : Int) (Operand.readLoc s))) n
  | .wait cls n imm, s, _ => postW s [] n (some (waitT cls imm))
  | .nop _ n, s, _ => postW s [] n none
  | .smov D S, s, _ => postW s (movW D S s) 1 none
  | .vmov n D a, s, _ => postW s (wUnary D id a s) n none
  | .vbin op n D a c, s, _ => postW s (op.W D a c s) n none
  | .vtern op n D a c e, s, _ => postW s (wTernary D op.F a c e s) n none
  | .lload n D S V, s, M => issuePost s (lloadW M (execOf s) (laneAddrs s S V 4 0) D) n
  | .lstore n .., s, _ => issuePost s [] n
  | .bload n D V R c, s, M => issuePost s (Buf.bloadW M s D V R c) n
  | .bstore n .., s, _ => issuePost s [] n

/-- The bytes after the instruction. -/
def TI.mem : TI → WaveState cfg → Bytes → Bytes
  | .lstore _ S V R, s, M => lstoreMem M (execOf s) (laneAddrs s S V 4 0) (4 * 1) (laneByte s R)
  | .bstore _ V R S c, s, M => lstoreMem M (Buf.bmask s R V c) (Buf.baddr s R V c) 4 (laneByte s S)
  | _, _, M => M

/-- The run-time requirement of a buffer access on the wave `s` (V# in `s[R:R+3]`, VGPR offset
`v[V]`, immediate offset `c`): the full wave32 EXEC, a V# of TYPE 0 without swizzle or
`OOB_SELECT`, ascending addresses of the lanes in range. -/
structure BPre (s : WaveState cfg) (R V c : Nat) : Prop where
  exec : execOf s = 0xFFFFFFFF#64
  ty : (Buf.bres s R).type = 0
  sw : (Buf.bres s R).swizzle = false
  oob : (Buf.bres s R).oobSelect = false
  asc : LaneAsc (Buf.bmask s R V c) (Buf.baddr s R V c) 4

/-- The run-time requirement of the step on the counters `w`, the layout `L` and the wave `s`. -/
def TI.Pre (w : WaitCounters) (L : Layout) : TI → WaveState cfg → Prop
  | .sload _ _ _ cnt S off, s => AccessOk L ⟨.read, sA S (off : Int) (Operand.readLoc s), 4 * cnt⟩
  | .wait cls _ imm, _ => (waitT cls imm).satisfied w = true
  | .lload _ _ S V, s => LaneAsc (execOf s) (laneAddrs s S V 4 0) 4 ∧
    ∀ l < 32, (execOf s).getLsbD l = true → AccessOk L ⟨.read, laneAddr s S V 4 0 l, 4⟩
  | .lstore _ S V _, s => LaneAsc (execOf s) (laneAddrs s S V 4 0) (4 * 1) ∧
    ∀ l < 32, (execOf s).getLsbD l = true → AccessOk L ⟨.write, laneAddr s S V 4 0 l, 4 * 1⟩
  | .bload _ _ V R c, s => BPre s R V c ∧ ∀ l < 32, Buf.bvalid s R V c l = true →
      AccessOk L ⟨.read, BitVec.ofNat 64 (Buf.baddr s R V c l), 4⟩
  | .bstore _ V R _ c, s => BPre s R V c ∧ ∀ l < 32, Buf.bvalid s R V c l = true →
      AccessOk L ⟨.write, BitVec.ofNat 64 (Buf.baddr s R V c l), 4⟩
  | _, _ => True

/-- The exit wave and bytes of a list. -/
def trun : List TI → WaveState cfg × Bytes → WaveState cfg × Bytes
  | [], x => x
  | i :: P, (s, M) => trun P (i.wave s M, i.mem s M)

/-- The run-time requirements of a list's run. -/
def TPre (w : WaitCounters) (L : Layout) : List TI → WaveState cfg × Bytes → Prop
  | [], _ => True
  | i :: P, (s, M) => i.Pre w L s ∧ TPre w L P (i.wave s M, i.mem s M)

/-! ## One step -/

/-- **One step keeps the run invariant**, with the wave and bytes `TI.wave`, `TI.mem`. -/
theorem minv_ti (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k : Nat} {i : TI}
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (hI : TI.Ok b code k i) (hpre : i.Pre w0 L s)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    k < code.size ∧ ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧
      MInv inp b code w0 L u (i.wave s M) (i.mem s M) ∧
      (i.wave s M).pc = b + BitVec.ofNat 64 (4 * (k + i.size)) := by
  cases i with
  | sload cls n D cnt S off =>
    obtain ⟨u, h1, h2⟩ := minv_sload hrel ⟨hroom.1, hroom.2.1⟩ hI hpre hJ hpc
    exact ⟨hI.lt, u, h1, h2, post_pc b _ n hpc⟩
  | wait cls n imm =>
    obtain ⟨u, h1, h2⟩ := minv_alu hrel hI (by simp only [Option.all_some]; exact hpre) hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc⟩
  | nop cls n =>
    obtain ⟨u, h1, h2⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc⟩
  | smov D S =>
    obtain ⟨u, h1, h2⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ 1 _ hpc⟩
  | vmov n D a =>
    obtain ⟨u, h1, h2⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc⟩
  | vbin op n D a c =>
    obtain ⟨u, h1, h2⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc⟩
  | vtern op n D a c e =>
    obtain ⟨u, h1, h2⟩ := minv_alu hrel hI rfl hJ hpc
    exact ⟨hI.1, u, h1, h2, pc_postW b _ n _ hpc⟩
  | lload n D S V =>
    obtain ⟨u, h1, h2⟩ := minv_lload hrel hroom.2.2.1 hI hpre.1 hpre.2 hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc⟩
  | lstore n S V R =>
    obtain ⟨u, h1, h2⟩ := minv_lstore hrel hroom.2.2.2 hI hpre.1 hpre.2 hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc⟩
  | bload n D V R c =>
    obtain ⟨hb, ha⟩ := hpre
    obtain ⟨u, h1, h2⟩ := Buf.minv_bload hrel hroom.2.2.1 hI hb.exec hb.ty hb.sw hb.oob hb.asc ha
      hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc⟩
  | bstore n V R S c =>
    obtain ⟨hb, ha⟩ := hpre
    obtain ⟨u, h1, h2⟩ := Buf.minv_bstore hrel hroom.2.2.2 hI hb.exec hb.ty hb.sw hb.oob hb.asc ha
      hJ hpc
    obtain ⟨F, hF, -⟩ := hI
    exact ⟨hF.lt, u, h1, h2, post_pc b _ n hpc⟩

/-- **The machine run of a list of instructions.** From the run invariant at word `k` of the
region, a list whose facts cover the code from `k` and whose run-time requirements hold, the
machine region runs to its exit, where the run invariant holds with the wave and bytes of
`trun`. -/
theorem trun_reach (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} (hs : code.size < 2 ^ 32)
    (hroom : w0.kmcnt.toNat < 30 ∧ w0.lgkmcnt.toNat < 62 ∧ w0.vmcnt.toNat < 63 ∧
      w0.vscnt.toNat < 63)
    (Pr : Isa.cdna5.State cfg → Prop) :
    ∀ (P : List TI) (k : Nat) (st : Isa.cdna5.State cfg) (s : WaveState cfg) (M : Bytes),
      BodyFacts b code k P → MInv inp b code w0 L st s M →
      s.pc = b + BitVec.ofNat 64 (4 * k) → TPre w0 L P (s, M) →
      ∃ u, Reach ((mregion b code.size Pr).sys (mmachine cfg Table.forms5 inp))
          ((mregion b code.size Pr).exitTest (mmachine cfg Table.forms5 inp)) st (.exit u) ∧
        MInv inp b code w0 L u (trun P (s, M)).1 (trun P (s, M)).2
  | [], k, st, s, M, hP, hJ, hpc, _ => by
    cases hP
    exact ⟨st, reach_end hJ hpc hs, hJ⟩
  | i :: P, k, st, s, M, .cons hI hP, hJ, hpc, ⟨hpre, hT⟩ => by
    obtain ⟨hk, u, h1, hJ', hpc'⟩ := minv_ti hrel hroom hI hpre hJ hpc
    obtain ⟨v, hv1, hv2⟩ := trun_reach hrel hs hroom Pr P (k + i.size) u _ _ hP hJ' hpc' hT
    exact ⟨v, reach_step hJ hpc hk hs h1 hv1, hv2⟩

end RjLLVM.Gen.Target
