-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Prog
import RjLLVM.Gen.Target.Check

/-!
# Control flow, target side: the facts of items by evaluation

`ciB_sound` gives the fact `CI.Ok b code k i` of one item from a Boolean check `ciB code k i`
(`decide +kernel`) and, for a straight-line instruction, the premises that are equalities of
functions (`Check.semL1`, `kernel_rfl`), as `RjLLVM.Gen.Target.Check.tiB_sound` does for `TI`.

The kinds with a check: the straight-line instructions (`ti`, `Check.tiB`), the SALU
operations into an SGPR (`smask`, `sarith`), `s_cmp` (`scmp`), the SALU writers of EXEC
(`xe` with `saven1` or `sexec`), and the branches (`brz`, `brc`). For the VALU compares
(`vcmp`, `xe` with `cmpx`) and `v_cndmask_b32` (`cnd`), `ciB` is `false`: `cfg_fact` proves
them with the tactics of `RjLLVM.Gen.CFG.Target.Isa`.

A SALU item runs the generated entry of its class (`Check.saluEntry?`,
`Families.Cdna5.Salu.genForm`) on the operands its slots pick (`Check.saluOps`). Each operation
fixes its class, the `rj_arith` entry and the shape (`smaskInfo`, `saopInfo`, `scmpInfo`); one
lemma per table checks them for every operation.

`cfacts_of_check` gives the facts of a body from one check of all items with a check
(`cfactsB`) and the facts of the other items (`CRest`, by tactics).

Adding a kind: one case of `ciB`, and one soundness lemma used in `ciB_sound`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Gen.Target (TI dOf)
open RjLLVM.Gen.Target.Check (baseB baseB_sound ssrcB ssrcB_sound saluEntry? saluOps tiB
  tiB_sound semL1 semR1)
open RjIsa.Exec.Cdna5.Salu (opAt)
open RjIsa.Operand (Write)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

namespace Check

/-! ## The generated SALU entries -/

/-- The SALU classes of the items. -/
def saluClasses : List Nat :=
  [1, 210, 212, 214, 222, 189, 190, 191, 192, 206, 207, 208, 209, 91, 92, 93, 94, 95, 96, 97, 98,
    99, 100, 101, 102, 48]

theorem salu_form {c : Nat} (hc : c ∈ saluClasses) :
    Table.forms5 c = (saluEntry? c).map Families.Cdna5.Salu.genForm := by
  simp only [saluClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> kernel_rfl

/-- The common checks of a SALU item of class `cls`: decode, bounds, class, no TTMP destination,
the entry, no operand across a register region, the shape `sh` of the entry (`none`: the entry
has no shape, `s_and_not1_saveexec_b32`), the first source `a`, the second source `c` when the
shape has two, and `rest` on the operands. -/
def saluCoreB (code : Array (BitVec 32)) (k cls n : Nat) (sh : Option SShape) (a c : SrcK)
    (rest : List Operand.Cdna5.Opnd → Bool) : Bool :=
  let d := dOf cls code k n
  let i := Step.Cdna5.instOfDecoded d
  baseB code k d n && PlainAlu cls && saluClasses.contains cls && noTtmp i.dsts &&
  match saluEntry? cls with
  | some e =>
    !((saluOps e i).any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) &&
      shapeOf e.spec == sh && ssrcB (opAt (saluOps e i) 0) a &&
      (!(sh.map SShape.twoSrc).getD false || ssrcB (opAt (saluOps e i) 1) c) &&
      rest (saluOps e i)
  | none => false

/-- What `saluCoreB` checks, with the entry `e`. -/
structure SaluCore (code : Array (BitVec 32)) (k cls n : Nat) (sh : Option SShape) (a c : SrcK)
    (rest : List Operand.Cdna5.Opnd → Bool) (e : Exec.Cdna5.Salu.Entry) : Prop where
  base : RjLLVM.Gen.Target.Check.Base code k (dOf cls code k n) n
  hp : PlainAlu cls = true
  he : saluEntry? cls = some e
  hf : Table.forms5 cls = some (Families.Cdna5.Salu.genForm e)
  hn : noTtmp (Step.Cdna5.instOfDecoded (dOf cls code k n)).dsts = true
  hx : ((saluOps e (Step.Cdna5.instOfDecoded (dOf cls code k n))).any
    fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false
  hsh : shapeOf e.spec = sh
  ha : SSrc (opAt (saluOps e (Step.Cdna5.instOfDecoded (dOf cls code k n))) 0) a
  hc : (sh.map SShape.twoSrc).getD false = true →
    SSrc (opAt (saluOps e (Step.Cdna5.instOfDecoded (dOf cls code k n))) 1) c
  rest : rest (saluOps e (Step.Cdna5.instOfDecoded (dOf cls code k n))) = true

theorem saluCoreB_sound {code : Array (BitVec 32)} {k cls n : Nat} {sh : Option SShape}
    {a c : SrcK}
    {rest : List Operand.Cdna5.Opnd → Bool} (h : saluCoreB code k cls n sh a c rest = true) :
    ∃ e, SaluCore code k cls n sh a c rest e := by
  unfold saluCoreB at h
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hb, hp⟩, hcls⟩, hn⟩, h⟩ := h
  have hf := salu_form hcls
  cases he : saluEntry? cls with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hf
    dsimp only at h
    simp only [Option.map_some] at hf
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨hx, hsh⟩, ha⟩, hc⟩, hr⟩ := h
    refine ⟨e, baseB_sound hb, hp, he, hf, hn, hx, hsh, ssrcB_sound ha, fun h2 => ?_, hr⟩
    rcases hc with hc | hc
    · rw [hc] at h2; cases h2
    · exact ssrcB_sound hc

/-! ## SALU operations into an SGPR (`smask`, `sarith`) and `s_cmp` (`scmp`) -/

/-- The class, `rj_arith` entry and shape of a lane-mask operation. -/
def smaskInfo : SOp → Nat × RjArith.Mirror × SShape
  | .mov => (1, RjArith.Api.rj_arith_s_mov_b32, .s1)
  | .and => (210, RjArith.Api.rj_arith_s_and_b32, .s2c)
  | .or => (212, RjArith.Api.rj_arith_s_or_b32, .s2c)
  | .xor => (214, RjArith.Api.rj_arith_s_xor_b32, .s2c)
  | .andn1 => (222, RjArith.Api.rj_arith_s_and_not1_b32, .s2c)

theorem smaskInfo_ok (op : SOp) :
    (saluEntry? (smaskInfo op).1).map (·.spec.mirror) = some (smaskInfo op).2.1 ∧
      MirrorS (smaskInfo op).2.2 (smaskInfo op).2.1 op.K ∧ (smaskInfo op).2.2.hasD = true ∧
      (smaskInfo op).2.2.hasScc = op.c := by
  cases op
  · exact ⟨by kernel_rfl, mirrorS_s_mov_b32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_and_b32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_or_b32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_xor_b32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_and_not1_b32, rfl, rfl⟩

/-- The class, `rj_arith` entry and shape of a SALU operation that writes SCC. -/
def saopInfo : SAOp → Nat × RjArith.Mirror × SShape
  | .addU => (189, RjArith.Api.rj_arith_s_add_co_u32, .s2c)
  | .subU => (190, RjArith.Api.rj_arith_s_sub_co_u32, .s2c)
  | .addI => (191, RjArith.Api.rj_arith_s_add_co_i32, .s2c)
  | .subI => (192, RjArith.Api.rj_arith_s_sub_co_i32, .s2c)
  | .minI => (206, RjArith.Api.rj_arith_s_min_i32, .s2c)
  | .minU => (207, RjArith.Api.rj_arith_s_min_u32, .s2c)
  | .maxI => (208, RjArith.Api.rj_arith_s_max_i32, .s2c)
  | .maxU => (209, RjArith.Api.rj_arith_s_max_u32, .s2c)

theorem saopInfo_ok (op : SAOp) :
    (saluEntry? (saopInfo op).1).map (·.spec.mirror) = some (saopInfo op).2.1 ∧
      MirrorS (saopInfo op).2.2 (saopInfo op).2.1 op.K ∧ (saopInfo op).2.2.hasD = true ∧
      (saopInfo op).2.2.hasScc = true := by
  cases op
  · exact ⟨by kernel_rfl, mirrorS_s_add_co_i32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_sub_co_i32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_add_co_u32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_sub_co_u32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_min_i32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_max_i32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_min_u32, rfl, rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_max_u32, rfl, rfl⟩

/-- The class and `rj_arith` entry of `s_cmp_<p>` with signedness `sg` (`scmpSg`). -/
def scmpInfo : CmpP → Bool → Option (Nat × RjArith.Mirror)
  | .eq, true => some (91, RjArith.Api.rj_arith_s_cmp_eq_i32)
  | .ne, true => some (92, RjArith.Api.rj_arith_s_cmp_lg_i32)
  | .sgt, true => some (93, RjArith.Api.rj_arith_s_cmp_gt_i32)
  | .sge, true => some (94, RjArith.Api.rj_arith_s_cmp_ge_i32)
  | .slt, true => some (95, RjArith.Api.rj_arith_s_cmp_lt_i32)
  | .sle, true => some (96, RjArith.Api.rj_arith_s_cmp_le_i32)
  | .eq, false => some (97, RjArith.Api.rj_arith_s_cmp_eq_u32)
  | .ne, false => some (98, RjArith.Api.rj_arith_s_cmp_lg_u32)
  | .ugt, false => some (99, RjArith.Api.rj_arith_s_cmp_gt_u32)
  | .uge, false => some (100, RjArith.Api.rj_arith_s_cmp_ge_u32)
  | .ult, false => some (101, RjArith.Api.rj_arith_s_cmp_lt_u32)
  | .ule, false => some (102, RjArith.Api.rj_arith_s_cmp_le_u32)
  | _, _ => none

theorem scmpInfo_ok {p : CmpP} {sg : Bool} {cls : Nat} {m : RjArith.Mirror}
    (h : scmpInfo p sg = some (cls, m)) :
    (saluEntry? cls).map (·.spec.mirror) = some m ∧ MirrorS .scmp m (scmpK p sg) := by
  cases p <;> cases sg <;> simp only [scmpInfo, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_eq_u32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_eq_i32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_lg_u32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_lg_i32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_lt_u32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_le_u32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_gt_u32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_ge_u32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_lt_i32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_le_i32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_gt_i32⟩
  · exact ⟨by kernel_rfl, mirrorS_s_cmp_ge_i32⟩

/-- The destination of a shape that writes `sD` is `D`. -/
def dstB (sh : SShape) (D : Nat) (ops : List Operand.Cdna5.Opnd) : Bool := sh.dstOf ops == some D

/-- A SALU operation of class `cls`, entry `m` and shape `sh` into `sD` (SCC when `c`). -/
theorem salu_into {code : Array (BitVec 32)} {k cls n D : Nat} {sh : SShape} {m : RjArith.Mirror}
    {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32} {a a' : SrcK} {c : Bool}
    (h : saluCoreB code k cls n (some sh) a a' (dstB sh D) = true)
    (hmir : (saluEntry? cls).map (·.spec.mirror) = some m) (hm : MirrorS sh m K)
    (hdd : sh.hasD = true) (hc : sh.hasScc = c) (b : BitVec 64) :
    InstOkW b code k n (wSalu (some D) c K a a') none := by
  obtain ⟨e, C⟩ := saluCoreB_sound h
  rw [C.he] at hmir
  simp only [Option.map_some, Option.some.injEq] at hmir
  have hdst := C.rest
  simp only [dstB, beq_iff_eq] at hdst
  exact smask_ok (f := Families.Cdna5.Salu.genForm e) (sp := e.spec) C.hp C.base.hk C.base.hs
    C.base.dec C.base.hsz C.hf rfl rfl C.hx C.hn C.hsh hmir hm C.ha C.hc hdst hdd hc

/-- `s_cmp_<p>` of class `cls` and entry `m` (only SCC is written). -/
theorem scmp_into {code : Array (BitVec 32)} {k cls n : Nat} {m : RjArith.Mirror}
    {K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32} {a c : SrcK}
    (h : saluCoreB code k cls n (some .scmp) a c (fun _ => true) = true)
    (hmir : (saluEntry? cls).map (·.spec.mirror) = some m) (hm : MirrorS .scmp m K)
    (b : BitVec 64) : InstOkW b code k n (wSalu none true K a c) none := by
  obtain ⟨e, C⟩ := saluCoreB_sound h
  rw [C.he] at hmir
  simp only [Option.map_some, Option.some.injEq] at hmir
  exact scmp_ok (f := Families.Cdna5.Salu.genForm e) (sp := e.spec) C.hp C.base.hk C.base.hs
    C.base.dec C.base.hsz C.hf rfl rfl C.hx C.hn C.hsh hmir hm C.ha (C.hc rfl)

/-- `scmp p sg`: the class of `scmpInfo`. -/
def scmpB (code : Array (BitVec 32)) (k : Nat) (p : CmpP) (sg : Bool) (n : Nat) (a c : SrcK) :
    Bool :=
  match scmpInfo p sg with
  | some (cls, _) => saluCoreB code k cls n (some .scmp) a c (fun _ => true)
  | none => false

theorem scmpB_sound {code : Array (BitVec 32)} {k : Nat} {p : CmpP} {sg : Bool} {n : Nat}
    {a c : SrcK} (h : scmpB code k p sg n a c = true) (b : BitVec 64) :
    InstOkW b code k n (wSalu none true (scmpK p sg) a c) none := by
  unfold scmpB at h
  split at h
  · rename_i cls m hi
    obtain ⟨hmir, hm⟩ := scmpInfo_ok hi
    exact scmp_into h hmir hm b
  · cases h

/-! ## The SALU writers of EXEC (`xe`) -/

theorem saven1_spec :
    (saluEntry? 48).map (·.spec) = some RjIsa.Exec.Gen.Cdna5.Salu.sAndNot1SaveexecB32Sop1 := by
  kernel_rfl

/-- `s_and_not1_saveexec_b32 sD, S` (class 48). -/
def saven1B (code : Array (BitVec 32)) (k n D : Nat) (S : SrcK) : Bool :=
  saluCoreB code k 48 n none S (.const 0) fun ops => sdstOf? (opAt ops 1) == some D

theorem saven1B_sound {code : Array (BitVec 32)} {k n D : Nat} {S : SrcK}
    (h : saven1B code k n D S = true) (b : BitVec 64) : InstOkE b code k n (wSaveN1 D S) := by
  obtain ⟨e, C⟩ := saluCoreB_sound h
  have hs := saven1_spec
  rw [C.he] at hs
  simp only [Option.map_some, Option.some.injEq] at hs
  have hdst := C.rest
  simp only [beq_iff_eq] at hdst
  refine saven1_ok (f := Families.Cdna5.Salu.genForm e) C.hp C.base.hk C.base.hs C.base.dec
    C.base.hsz C.hf rfl ?_ C.hx C.hn C.ha hdst
  rw [← hs]

/-- The class and `rj_arith` entry of `s_<op>_b32 exec_lo, a, c` (not `s_mov_b32`). -/
def sexecInfo : SOp → Option (Nat × RjArith.Mirror)
  | .and => some (210, RjArith.Api.rj_arith_s_and_b32)
  | .or => some (212, RjArith.Api.rj_arith_s_or_b32)
  | .xor => some (214, RjArith.Api.rj_arith_s_xor_b32)
  | .andn1 => some (222, RjArith.Api.rj_arith_s_and_not1_b32)
  | .mov => none

theorem sexecInfo_ok {op : SOp} {cls : Nat} {m : RjArith.Mirror}
    (h : sexecInfo op = some (cls, m)) :
    (saluEntry? cls).map (·.spec.mirror) = some m ∧ MirrorS .s2c m op.K ∧
      ∀ a b c, op.K a b c = RjArith.Scalar.withScc (op.F a b) := by
  cases op <;> simp only [sexecInfo, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  · exact ⟨by kernel_rfl, mirrorS_s_and_b32, fun _ _ _ => rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_or_b32, fun _ _ _ => rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_xor_b32, fun _ _ _ => rfl⟩
  · exact ⟨by kernel_rfl, mirrorS_s_and_not1_b32, fun _ _ _ => rfl⟩

/-- `s_<op>_b32 exec_lo, a, c`. -/
def sexecB (code : Array (BitVec 32)) (k n : Nat) (op : SOp) (a c : SrcK) : Bool :=
  match sexecInfo op with
  | some (cls, _) => saluCoreB code k cls n (some .s2c) a c fun ops => execLoDst (opAt ops 2)
  | none => false

theorem sexecB_sound {code : Array (BitVec 32)} {k n : Nat} {op : SOp} {a c : SrcK}
    (h : sexecB code k n op a c = true) (b : BitVec 64) :
    InstOkE b code k n (wExecOp op.F a c) := by
  unfold sexecB at h
  split at h
  · rename_i cls m hi
    obtain ⟨hmir, hm, hK⟩ := sexecInfo_ok hi
    obtain ⟨e, C⟩ := saluCoreB_sound h
    rw [C.he] at hmir
    simp only [Option.map_some, Option.some.injEq] at hmir
    exact sexec_ok (f := Families.Cdna5.Salu.genForm e) (sp := e.spec) C.hp C.base.hk C.base.hs
      C.base.dec C.base.hsz C.hf rfl rfl C.hx C.hn C.hsh hmir hm hK C.ha (C.hc rfl) C.rest
  · cases h

/-! ## Branches -/

/-- The branch checks of class `cls` at word `k`: the target word `t`, SIMM16 `j`. -/
def branchB (code : Array (BitVec 32)) (k cls n j t : Nat) : Bool :=
  let d := dOf cls code k n
  let i := Step.Cdna5.instOfDecoded d
  baseB code k d n && PlainAlu cls &&
    BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 ==
      BitVec.ofNat 64 (4 * t) &&
    noTtmp i.dsts && RjIsa.Exec.Families.Cdna5.Sctrl.simm i == j && i.words.size == n

theorem brzB_sound {code : Array (BitVec 32)} {k n j t : Nat} (h : branchB code k 157 n j t = true)
    (b : BitVec 64) : BrOkT b code k n j t := by
  simp only [branchB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hp⟩, ht⟩, hn⟩, hj⟩, hz⟩ := h
  have B := baseB_sound hb
  exact brt_ok hp B.hk B.hs B.dec B.hsz ht hn hj hz

theorem brcB_sound {code : Array (BitVec 32)} {k cls n j t : Nat}
    (hcls : (cls == 152 || cls == 153 || cls == 154) = true)
    (h : branchB code k cls n j t = true) (b : BitVec 64) : BrOkC b code k n j t cls := by
  simp only [branchB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hp⟩, ht⟩, hn⟩, hj⟩, hz⟩ := h
  have B := baseB_sound hb
  simp only [Bool.or_eq_true, beq_iff_eq] at hcls
  exact brc_ok (by rcases hcls with (h | h) | h <;> simp [h]) hp B.hk B.hs B.dec B.hsz ht hn hj hz

/-! ## One item -/

/-- The checks of one item at word `k`; `false` for the VALU compares and `v_cndmask_b32`. -/
def ciB (code : Array (BitVec 32)) (k : Nat) : CI → Bool
  | .ti i => tiB code k i
  | .smask op n D a c => saluCoreB code k (smaskInfo op).1 n (some (smaskInfo op).2.2) a c
      (dstB (smaskInfo op).2.2 D)
  | .sarith op n D a c => saluCoreB code k (saopInfo op).1 n (some (saopInfo op).2.2) a c
      (dstB (saopInfo op).2.2 D)
  | .scmp p sg n a c => scmpB code k p sg n a c
  | .xe n (.saven1 D S) => saven1B code k n D S
  | .xe n (.sexec op a c) => sexecB code k n op a c
  | .brz n j t => branchB code k 157 n j t
  | .brc cls n j t => (cls == 152 || cls == 153 || cls == 154) && branchB code k cls n j t
  | _ => false

/-- The left sides of the premises of one item that are equalities of functions. -/
def ciSemL (code : Array (BitVec 32)) (k : Nat) : CI → List RjLLVM.Gen.Target.Check.Sem
  | .ti i => semL1 code k i
  | _ => []

/-- The right sides (`ciSemL`). -/
def ciSemR (code : Array (BitVec 32)) (k : Nat) : CI → List RjLLVM.Gen.Target.Check.Sem
  | .ti i => semR1 code k i
  | _ => []

theorem ciB_sound {code : Array (BitVec 32)} {k : Nat} {i : CI} (h : ciB code k i = true)
    (hs : ciSemL code k i = ciSemR code k i) (b : BitVec 64) : CI.Ok b code k i := by
  cases i with
  | ti i => exact tiB_sound h hs b
  | smask op n D a c =>
    obtain ⟨hmir, hm, hdd, hc⟩ := smaskInfo_ok op
    exact salu_into h hmir hm hdd hc b
  | sarith op n D a c =>
    obtain ⟨hmir, hm, hdd, hc⟩ := saopInfo_ok op
    exact salu_into h hmir hm hdd hc b
  | scmp p sg n a c => exact scmpB_sound h b
  | xe n x =>
    cases x with
    | saven1 D S => exact saven1B_sound h b
    | sexec op a c => exact sexecB_sound h b
    | cmpx => cases h
  | brz n j t => exact brzB_sound h b
  | brc cls n j t =>
    simp only [ciB, Bool.and_eq_true] at h
    exact brcB_sound h.1 h.2 b
  | vcmp => cases h
  | cnd => cases h

/-! ## A body -/

/-- The items without a check (`ciB` is `false`): the VALU compares and `v_cndmask_b32`. -/
def deferred : CI → Bool
  | .xe _ (.cmpx ..) | .vcmp .. | .cnd .. => true
  | _ => false

/-- The facts of the items without a check, from word `k` (`True` for the others). -/
def CRest (b : BitVec 64) (code : Array (BitVec 32)) : Nat → List CI → Prop
  | _, [] => True
  | k, i :: P => (deferred i = true → CI.Ok b code k i) ∧ CRest b code (k + i.size) P

/-- **The checks of a body** from word `k`: each item that is not `deferred` (`ciB`), and the
list ends at the end of the code. -/
def cfactsB (code : Array (BitVec 32)) : Nat → List CI → Bool
  | k, [] => k == code.size
  | k, i :: P => (deferred i || ciB code k i) && cfactsB code (k + i.size) P

/-- The left sides of the premises of a body that are equalities of functions (`ciSemL`). -/
def cSemL (code : Array (BitVec 32)) : Nat → List CI → List RjLLVM.Gen.Target.Check.Sem
  | _, [] => []
  | k, i :: P => ciSemL code k i ++ cSemL code (k + i.size) P

/-- The right sides (`cSemL`). -/
def cSemR (code : Array (BitVec 32)) : Nat → List CI → List RjLLVM.Gen.Target.Check.Sem
  | _, [] => []
  | k, i :: P => ciSemR code k i ++ cSemR code (k + i.size) P

theorem ciSemL_length (code : Array (BitVec 32)) (k : Nat) (i : CI) :
    (ciSemL code k i).length = (ciSemR code k i).length := by
  cases i <;> simp only [ciSemL, ciSemR, List.length_nil]
  exact RjLLVM.Gen.Target.Check.semL1_length code k _

/-- **The facts of a body with control flow** from one Boolean check of the items with a check
(`cfactsB`), the premises that are equalities of functions (`cSemL`, `cSemR`), and the facts of
the other items (`CRest`). -/
theorem cfacts_of_check {b : BitVec 64} {code : Array (BitVec 32)} {k : Nat} {P : List CI}
    (h : cfactsB code k P = true) (hs : cSemL code k P = cSemR code k P)
    (hr : CRest b code k P) : CFacts b code k P := by
  induction P generalizing k with
  | nil =>
    simp only [cfactsB, beq_iff_eq] at h
    subst h
    exact .nil
  | cons i P ih =>
    simp only [cfactsB, Bool.and_eq_true, Bool.or_eq_true] at h
    simp only [cSemL, cSemR] at hs
    obtain ⟨h1, h2⟩ := List.append_inj hs (ciSemL_length code k i)
    refine .cons ?_ (ih h.2 h2 hr.2)
    rcases h.1 with hd | hc
    · exact hr.1 hd
    · exact ciB_sound hc h1 b

end Check

end RjLLVM.Gen.CFG.Target
