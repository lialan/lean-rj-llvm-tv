-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Target.Prog
import RjLLVM.Gen.Target.Check

/-!
# Control flow, target side: the facts of items by evaluation

`ciB_sound` gives the fact `CI.Ok b code k i` of one item from a Boolean check `ciB code k i`
(`decide +kernel`) and, for a straight-line instruction, the premises that are equalities of
functions (`Check.semL1`, `kernel_rfl`), as `RjLLVM.Gen.Target.Check.tiB_sound` does for `TI`.

Every kind has a check: the straight-line instructions (`ti`, `Check.tiB`), the SALU
operations into an SGPR (`smask`, `sarith`), `s_cmp` (`scmp`), the EXEC writers (`xe`: CMPX,
`saven1`, `sexec`), the branches (`brz`, `brc`), the VALU compares into VCC or an SGPR (`vcmp`)
and `v_cndmask_b32` (`cnd`).

A SALU item runs the generated entry of its class (`Check.saluEntry?`,
`Families.Cdna5.Salu.genForm`) on the operands its slots pick (`Check.saluOps`). Each operation
fixes its class, the `rj_arith` entry and the shape (`smaskInfo`, `saopInfo`, `scmpInfo`); one
lemma per table checks them for every operation.

A VALU compare or `v_cndmask_b32` runs the shape of its class's VINT descriptor
(`RjLLVM.Gen.Target.Check.vintSpec?`) on the decoded operands. The checks of the shape fields
(`vcmpB`, `cndB`) make that run `cmpBodyF` or `cndBody`; the class of each predicate fixes the
descriptor and the `rj_arith` entry (`vcmp32_form`, `vcmp32_mirror`, ...).

`cfacts_of_check` gives the facts of a body from one check of all items (`cfactsB`).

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

/-! ## VALU compares (`vcmp`, `xe` with `cmpx`) and `v_cndmask_b32` (`cnd`)

A VINT class runs its descriptor's shape on the decoded operands off the DPP path
(`RjLLVM.Gen.Target.Check.specBody_inst`). The `cmp` shape is `cmpBodyF` and the `cndmask`
shape is `cndBody` when the checks hold: no DPP, a zero modifier word, unstaged sources,
32-bit inputs and a predicate that is not constant (`cmp`), no 16-bit half (`cndmask`). The
descriptor and the `rj_arith` entry of each class are fixed per predicate (`vcmp_form`,
`vcmp_mirror`, ...). -/

section Valu
open RjIsa.Exec.Cdna5 (Src)
open RjIsa.Exec.Cdna5.Vint (Shape MaskCommit Cond)
open RjIsa.Exec.Hand.Cdna5.Vint (specBody specForm condRead runShape slotSrc evalMods)
open RjLLVM.Gen.Target.Check (vintSpec? slotOf modsOf slotB slotB_sound specBody_inst Base)

/-- The `cmp` shape with 32-bit inputs, a predicate that is not constant, a zero modifier word
and unstaged sources is `cmpBodyF`. -/
theorem runShape_cmp {m : RjArith.Mirror} {mods : List RjIsa.Exec.Cdna5.Vint.Term}
    {sa sb sd : RjIsa.Exec.Cdna5.Vint.Slot} {commit : MaskCommit} {x : RjIsa.Exec.Cdna5.Dpp.Ctx}
    {entry : String} {d : Decode.Cdna5.DecodedInst} {ss : List Src}
    {dsts : List Operand.Cdna5.Opnd} (hmv : evalMods d ss dsts mods = 0)
    (hsa : slotSrc ss dsts sa = { o := (slotSrc ss dsts sa).o })
    (hsb : slotSrc ss dsts sb = { o := (slotSrc ss dsts sb).o }) :
    runShape (.cmp m 32 32 false mods sa sb commit sd) x entry cfg d ss dsts =
      cmpBodyF entry m (slotSrc ss dsts sa).o (slotSrc ss dsts sb).o (fun r =>
        Glue.Cdna5.runMaskCommit cfg (slotSrc ss dsts sd).o commit
          (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult x r)) := by
  unfold cmpBodyF
  rw [← hsa, ← hsb]
  simp only [runShape, hmv]

/-- The `cndmask` shape without a 16-bit half, with a zero modifier word and unstaged sources is
`cndBody`. -/
theorem runShape_cnd {m : RjArith.Mirror} {mods : List RjIsa.Exec.Cdna5.Vint.Term}
    {dd sa sb : RjIsa.Exec.Cdna5.Vint.Slot} {cond : Cond} {x : RjIsa.Exec.Cdna5.Dpp.Ctx}
    {entry : String} {d : Decode.Cdna5.DecodedInst} {ss : List Src}
    {dsts : List Operand.Cdna5.Opnd} (hmv : evalMods d ss dsts mods = 0)
    (hsa : slotSrc ss dsts sa = { o := (slotSrc ss dsts sa).o })
    (hsb : slotSrc ss dsts sb = { o := (slotSrc ss dsts sb).o }) :
    runShape (.cndmask m mods false dd sa sb cond) x entry cfg d ss dsts =
      cndBody entry m (slotSrc ss dsts dd).o (slotSrc ss dsts sa).o (slotSrc ss dsts sb).o
        (condRead cfg ss dsts cond) := by
  unfold cndBody
  rw [← hsa, ← hsb]
  simp only [runShape, hmv]

/-- The `rj_arith` entry of a compare shape. -/
def cmpM : Shape → Option RjArith.Mirror
  | .cmp m .. => some m
  | _ => none

/-- A 32-bit integer compare of class `cls` (`n` words at word `k`) from `a`, `c` without
modifiers, whose mask goes to `cm`; `sdB` checks the operand of the mask destination slot. -/
def vcmpB (code : Array (BitVec 32)) (k cls n : Nat) (cm : MaskCommit) (a c : SrcK)
    (sdB : Operand.Cdna5.Opnd → Bool) : Bool :=
  let d := dOf cls code k n
  baseB code k d n && PlainAlu cls && !Hand.Cdna5.Dpp.isModifierPath d &&
  match vintSpec? cls with
  | some s =>
    match s.shape with
    | .cmp _ bA bB kc mods sa sb commit sd =>
      bA == 32 && bB == 32 && !kc && modsOf d mods == 0 && commit == cm && slotB d sa a &&
        slotB d sb c &&
        !([(slotOf d sa).o, (slotOf d sb).o].any fun o =>
          RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) &&
        sdB (slotOf d sd).o
    | _ => false
  | none => false

/-- What `vcmpB` checks: the premises of `vcmp32_ok`, `vcmp64_ok` and `cmpx_ok`. -/
theorem vcmpB_sound {code : Array (BitVec 32)} {k cls n : Nat} {cm : MaskCommit} {a c : SrcK}
    {sdB : Operand.Cdna5.Opnd → Bool} {m : RjArith.Mirror}
    (hf : Table.forms5 cls = (vintSpec? cls).map specForm)
    (hmir : (vintSpec? cls).bind (fun s => cmpM s.shape) = some m)
    (h : vcmpB code k cls n cm a c sdB = true) :
    ∃ (name : String) (f : Cdna5.Form) (bd : WaveConfig → Cdna5.Inst → Body)
      (oa oc o : Operand.Cdna5.Opnd),
      Base code k (dOf cls code k n) n ∧ PlainAlu cls = true ∧
      Table.forms5 (dOf cls code k n).cls = some f ∧ f.kernel = .body bd ∧ f.isSalu = false ∧
      bd cfg (Step.Cdna5.instOfDecoded (dOf cls code k n)) =
        cmpBodyF name m oa oc (fun r => Glue.Cdna5.runMaskCommit cfg o cm
          (RjIsa.Exec.Hand.Cdna5.Dpp.Ctx.cmpResult RjIsa.Exec.Cdna5.Dpp.Ctx.plain r)) ∧
      ([oa, oc].any fun o => RjIsa.Operand.scalarPairCrossesRegion cfg o.ev) = false ∧
      SrcIs oa a ∧ SrcIs oc c ∧ sdB o = true := by
  unfold vcmpB at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨hb, hp⟩, hmod⟩, h⟩ := h
  have B := baseB_sound hb
  generalize hd : dOf cls code k n = d at h B hmod ⊢
  have hcls : d.cls = cls := by rw [← hd]
  cases hs : vintSpec? cls with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h hf hmir
    dsimp only at h
    simp only [Option.map_some, Option.bind_some] at hf hmir
    cases hsh : s.shape
    case cmp m' bA bB kc mods sa sb commit sd =>
      rw [hsh] at h hmir
      dsimp only at h
      simp only [cmpM, Option.some.injEq] at hmir
      subst hmir
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbA, hbB⟩, hkc⟩, hmv⟩, hcm⟩, ha⟩, hc⟩, hxa⟩, hsd⟩ := h
      subst hbA hbB hkc hcm
      obtain ⟨hsa, ha⟩ := slotB_sound ha
      obtain ⟨hsb, hc⟩ := slotB_sound hc
      refine ⟨s.entry, specForm s, specBody s, (slotOf d sa).o, (slotOf d sb).o, (slotOf d sd).o,
        B, hp, by rw [hcls]; exact hf, rfl, rfl, ?_, hxa, ha, hc, hsd⟩
      rw [specBody_inst hmod, hsh]
      exact runShape_cmp hmv hsa hsb
    all_goals (rw [hsh] at h; dsimp only at h; cases h)

/-! ### The descriptors of the compares -/

theorem vcmp32_form (p : CmpP) :
    Table.forms5 p.cmpE32Cls = (vintSpec? p.cmpE32Cls).map specForm := by
  cases p <;> kernel_rfl

theorem vcmp32_mirror (p : CmpP) : (vintSpec? p.cmpE32Cls).bind (fun s => cmpM s.shape) =
    some (RjArith.Api.CompareInt.mirrorWave32 .b32 p.icmpOf.1 p.icmpOf.2) := by
  cases p <;> kernel_rfl

theorem vcmp64_form (p : CmpP) :
    Table.forms5 p.cmpE64Cls = (vintSpec? p.cmpE64Cls).map specForm := by
  cases p <;> kernel_rfl

theorem vcmp64_mirror (p : CmpP) : (vintSpec? p.cmpE64Cls).bind (fun s => cmpM s.shape) =
    some (RjArith.Api.CompareInt.mirrorWave32 .b32 p.icmpOf.1 p.icmpOf.2) := by
  cases p <;> kernel_rfl

theorem cmpx_form (p : CmpP) :
    Table.forms5 p.cmpxCls = (vintSpec? p.cmpxCls).map specForm := by
  cases p <;> kernel_rfl

theorem cmpx_mirror (p : CmpP) : (vintSpec? p.cmpxCls).bind (fun s => cmpM s.shape) =
    some (RjArith.Api.CompareInt.mirrorWave32 .b32 p.icmpOf.1 p.icmpOf.2) := by
  cases p <;> kernel_rfl

/-! ### The compare items -/

/-- `v_cmp_<p>_e32 a, c` (class `p.cmpE32Cls`): the mask into VCC. -/
def vcmp32B (code : Array (BitVec 32)) (k : Nat) (p : CmpP) (n : Nat) (a c : SrcK) : Bool :=
  vcmpB code k p.cmpE32Cls n .vcc a c fun _ => true

theorem vcmp32B_sound {code : Array (BitVec 32)} {k : Nat} {p : CmpP} {n : Nat} {a c : SrcK}
    (h : vcmp32B code k p n a c = true) (b : BitVec 64) :
    InstOkW b code k n (wCmpF .vccLo true p.f a c) none := by
  obtain ⟨_, _, _, _, _, _, B, hp, hf, hkern, hsalu, hbody, hxa, ha, hc, -⟩ :=
    vcmpB_sound (vcmp32_form p) (vcmp32_mirror p) h
  exact vcmp32_ok hp B.hk B.hs B.dec B.hsz hf hkern hsalu hbody rfl hxa ha hc
    (commitIs_vccF _ rfl _)

/-- `v_cmp_<p>_e64 sD, a, c` (class `p.cmpE64Cls`): the mask into `sD`. -/
def vcmp64B (code : Array (BitVec 32)) (k : Nat) (p : CmpP) (n D : Nat) (a c : SrcK) : Bool :=
  vcmpB code k p.cmpE64Cls n .sdst a c fun o => sdstOf? o == some D

theorem vcmp64B_sound {code : Array (BitVec 32)} {k : Nat} {p : CmpP} {n D : Nat} {a c : SrcK}
    (h : vcmp64B code k p n D a c = true) (b : BitVec 64) :
    InstOkW b code k n (wCmpF (.sgpr D) false p.f a c) none := by
  obtain ⟨_, _, _, _, _, _, B, hp, hf, hkern, hsalu, hbody, hxa, ha, hc, hsd⟩ :=
    vcmpB_sound (vcmp64_form p) (vcmp64_mirror p) h
  simp only [beq_iff_eq] at hsd
  exact vcmp64_ok hp B.hk B.hs B.dec B.hsz hf hkern hsalu hbody rfl hxa ha hc
    (commitIs_sdstF _ rfl hsd) (sdstOf_le hsd)

/-- `v_cmpx_<p>_e32 a, c` (class `p.cmpxCls`): EXEC := EXEC ∧ compare. -/
def cmpxB (code : Array (BitVec 32)) (k : Nat) (p : CmpP) (n : Nat) (a c : SrcK) : Bool :=
  vcmpB code k p.cmpxCls n .exec a c fun _ => true

theorem cmpxB_sound {code : Array (BitVec 32)} {k : Nat} {p : CmpP} {n : Nat} {a c : SrcK}
    (h : cmpxB code k p n a c = true) (b : BitVec 64) :
    InstOkE b code k n (wCmpxF p.f a c) := by
  obtain ⟨_, _, _, _, _, _, B, hp, hf, hkern, hsalu, hbody, hxa, ha, hc, -⟩ :=
    vcmpB_sound (cmpx_form p) (cmpx_mirror p) h
  exact cmpx_ok hp B.hk B.hs B.dec B.hsz hf hkern hsalu hbody rfl hxa ha hc
    (commitX_execF _ rfl _)

/-! ### `v_cndmask_b32` -/

/-- The `rj_arith` entry of a `cndmask` shape. -/
def cndM : Shape → Option RjArith.Mirror
  | .cndmask m .. => some m
  | _ => none

/-- The class of `v_cndmask_b32` with the mask cell `mcell x`: 563 (`_e32`, VCC_LO), 724
(`_e64`, an SGPR). -/
def cndCls : Option Nat → Nat
  | none => 563
  | some _ => 724

theorem cnd_form (x : Option Nat) :
    Table.forms5 (cndCls x) = (vintSpec? (cndCls x)).map specForm := by
  cases x <;> kernel_rfl

theorem cnd_mirror (x : Option Nat) : (vintSpec? (cndCls x)).bind (fun s => cndM s.shape) =
    some RjArith.Api.rj_arith_v_cndmask_b32_w32 := by
  cases x <;> kernel_rfl

/-- The condition of a `cndmask` shape is the mask cell `mcell x`: VCC (`none`), or a scalar
source that is `s[D]` (`some D`). -/
def condB (d : Decode.Cdna5.DecodedInst) : Cond → Option Nat → Bool
  | .vcc, none => true
  | .sgpr sl, some D => ssrcOf? (slotOf d sl).o == some D
  | _, _ => false

theorem condB_sound {d : Decode.Cdna5.DecodedInst} {cond : Cond} {x : Option Nat}
    (h : condB d cond x = true) :
    CondIs (condRead cfg (Src.ofList (Step.Cdna5.instOfDecoded d).srcs)
      (Step.Cdna5.instOfDecoded d).dsts cond) (mcell x) := by
  cases cond with
  | vcc =>
    cases x with
    | none => exact condIs_vcc _ _
    | some => cases h
  | sgpr sl =>
    cases x with
    | none => cases h
    | some D =>
      simp only [condB, beq_iff_eq] at h
      exact condIs_scalar _ _ sl (scalarIs_sgpr h)

/-- `v_cndmask_b32 v[r], a, c, mcell x` without modifiers (class `cndCls x`). -/
def cndB (code : Array (BitVec 32)) (k n r : Nat) (a c : SrcK) (x : Option Nat) : Bool :=
  let d := dOf (cndCls x) code k n
  baseB code k d n && PlainAlu (cndCls x) && !Hand.Cdna5.Dpp.isModifierPath d &&
  match vintSpec? (cndCls x) with
  | some s =>
    match s.shape with
    | .cndmask _ mods half dd sa sb cond =>
      modsOf d mods == 0 && !half && vgprOf? (slotOf d dd).o == some r && slotB d sa a &&
        slotB d sb c && condB d cond x
    | _ => false
  | none => false

theorem cndB_sound {code : Array (BitVec 32)} {k n r : Nat} {a c : SrcK} {x : Option Nat}
    (h : cndB code k n r a c x = true) (b : BitVec 64) :
    InstOkW b code k n (wCnd r a c (mcell x)) none := by
  have hf := cnd_form x
  have hmir := cnd_mirror x
  unfold cndB at h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨hb, hp⟩, hmod⟩, h⟩ := h
  have B := baseB_sound hb
  generalize hd : dOf (cndCls x) code k n = d at h B hmod
  have hcls : d.cls = cndCls x := by rw [← hd]
  cases hs : vintSpec? (cndCls x) with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h hf hmir
    dsimp only at h
    simp only [Option.map_some, Option.bind_some] at hf hmir
    cases hsh : s.shape
    case cndmask m' mods half dd sa sb cond =>
      rw [hsh] at h hmir
      dsimp only at h
      simp only [cndM, Option.some.injEq] at hmir
      subst hmir
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨hmv, hhalf⟩, hdst⟩, ha⟩, hc⟩, hx⟩ := h
      subst hhalf
      obtain ⟨hsa, ha⟩ := slotB_sound ha
      obtain ⟨hsb, hc⟩ := slotB_sound hc
      have hbody : specBody s cfg (Step.Cdna5.instOfDecoded d) =
          cndBody s.entry RjArith.Api.rj_arith_v_cndmask_b32_w32 (slotOf d dd).o
            (slotOf d sa).o (slotOf d sb).o
            (condRead cfg (Src.ofList (Step.Cdna5.instOfDecoded d).srcs)
              (Step.Cdna5.instOfDecoded d).dsts cond) := by
        rw [specBody_inst hmod, hsh]
        exact runShape_cnd hmv hsa hsb
      exact (instOk_cnd (by rw [hcls]; exact hp) B.hk B.hs B.dec B.hsz (by rw [hcls]; exact hf)
        rfl rfl mirrorC_cndmask hbody hdst ha hc (condB_sound hx)).w
    all_goals (rw [hsh] at h; dsimp only at h; cases h)

end Valu

/-! ## One item -/

/-- The checks of one item at word `k`. -/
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
  | .xe n (.cmpx p a c) => cmpxB code k p n a c
  | .vcmp p n none a c => vcmp32B code k p n a c
  | .vcmp p n (some D) a c => vcmp64B code k p n D a c
  | .cnd n r a c x => cndB code k n r a c x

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
    | cmpx p a c => exact cmpxB_sound h b
  | brz n j t => exact brzB_sound h b
  | brc cls n j t =>
    simp only [ciB, Bool.and_eq_true] at h
    exact brcB_sound h.1 h.2 b
  | vcmp p n D a c =>
    cases D with
    | none => exact vcmp32B_sound h b
    | some D => exact vcmp64B_sound h b
  | cnd n r a c x => exact cndB_sound h b

/-! ## A body -/

/-- **The checks of a body** from word `k`: each item (`ciB`), and the list ends at the end of
the code. -/
def cfactsB (code : Array (BitVec 32)) : Nat → List CI → Bool
  | k, [] => k == code.size
  | k, i :: P => ciB code k i && cfactsB code (k + i.size) P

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

/-- **The facts of a body with control flow** from one Boolean check of the items (`cfactsB`)
and the premises that are equalities of functions (`cSemL`, `cSemR`). -/
theorem cfacts_of_check {b : BitVec 64} {code : Array (BitVec 32)} {k : Nat} {P : List CI}
    (h : cfactsB code k P = true) (hs : cSemL code k P = cSemR code k P) : CFacts b code k P := by
  induction P generalizing k with
  | nil =>
    simp only [cfactsB, beq_iff_eq] at h
    subst h
    exact .nil
  | cons i P ih =>
    simp only [cfactsB, Bool.and_eq_true] at h
    simp only [cSemL, cSemR] at hs
    obtain ⟨h1, h2⟩ := List.append_inj hs (ciSemL_length code k i)
    exact .cons (ciB_sound h.1 h1 b) (ih h.2 h2)

end Check

end RjLLVM.Gen.CFG.Target
