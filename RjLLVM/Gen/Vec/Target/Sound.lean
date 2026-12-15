-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.ExprFacts
import RjLLVM.Gen.Target.Sound

/-!
# The vector class, target side: the analysis is sound

`vrun_sound`: if the abstract interpretation `VAState.run` of a list of `VTI` succeeds, then on a
wave and bytes that the abstract state describes (`VRel`), the run-time requirements of the list
hold (`VTPre`) and the exit wave and bytes of `vtrun` are described by the final abstract state.
The requirements need the final state's accesses to be allowed (`VBnd`).

The values are those of the body's entry wave `s0` and the entry bytes `M`:

* `venv ps M s0 l`: the byte `x` of pointer parameter `p` is the entry byte at
  `argPtr ps M s0 p + x`, `arg i` the kernarg dword of parameter `i`, `lane` is `l`;
* `stMem ps M s0 stores M`: the bytes after the stores `stores`, in program order, each one by
  every lane `l < 32` at `argPtr + stride * l + off` (`lstoreMem`).
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjLLVM.Gen.Vec RjLLVM.Gen.Vec.VExpr
open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (kernAddr kernAddr_eq)
open RjLLVM.Gen.Target (TI SV SVOk argPtr kargOff paramAt paramAt_spec sA_toNat accessOk_sub
  cellAfter_loadW_vgpr waitT BOp DOp VOp)
open RjLLVM.Gen.Source (AccKind)

set_option warn.classDefReducibility false
attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The values -/

/-- The environment of lane `l` (module docstring). -/
def venv (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (l : Nat) : VEnv where
  mem p x := M ((argPtr ps M s0 p).toNat + x)
  arg i := wordOf M ((kernAddr s0).toNat + kargOff ps i)
  lane := l

/-- The machine kind of an access. -/
def accKind : AccKind → AccessKind
  | .read => .read
  | .write => .write

/-- The address of lane `l` of an access. -/
def accAddr (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (a : VAcc) (l : Nat) : Nat :=
  (argPtr ps M s0 a.param).toNat + a.stride * l + a.off

/-- The lane addresses of a store. -/
def stAddrs (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (st : VStore) : Nat → Nat :=
  fun l => (argPtr ps M s0 st.param).toNat + st.stride * l + st.off

/-- The bytes of a store: byte `j` of lane `l` is byte `j` of the value in lane `l`. -/
def stBytes (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (st : VStore) :
    Nat → Nat → BitVec 8 :=
  fun l j => BitVec.ofNat 8 ((st.val.byte j).eval (venv ps M s0 l))

/-- One store on the bytes `N`, by the EXEC lanes of `s0`. -/
def stStep (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (N : Bytes) (st : VStore) : Bytes :=
  lstoreMem N (execOf s0) (stAddrs ps M s0 st) st.size (stBytes ps M s0 st)

/-- The bytes after the stores, in program order. -/
def stMem (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (stores : List VStore) (N : Bytes) :
    Bytes :=
  stores.foldl (stStep ps M s0) N

/-! ## The relation -/

/-- The wave `t` and bytes `Mt` meet the abstract state `A` (entry wave `s0`, entry bytes `M`). -/
structure VRel (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (A : VAState)
    (t : WaveState cfg) (Mt : Bytes) : Prop where
  exec : execOf t = execOf s0
  mode : t.readCell .mode = s0.readCell .mode
  sg : ∀ j, SVOk ps M s0 (A.sg j) (t.readCell (.sgpr j))
  vg : ∀ r e, A.vg r = some e → e.width = 32 ∧
    ∀ l < 32, t.readCell (.vgpr r l) = BitVec.ofNat 32 (e.eval (venv ps M s0 l))
  mem : Mt = stMem ps M s0 A.stores M

/-- The accesses of the abstract state are allowed. -/
structure VBnd (ps : List Param) (L : Layout) (M : Bytes) (s0 : WaveState cfg) (A : VAState) :
    Prop where
  karg : AccessOk L ⟨.read, kernAddr s0, A.kmax⟩
  acc : ∀ a ∈ A.accs, ∀ l < 32,
    AccessOk L ⟨accKind a.kind, BitVec.ofNat 64 (accAddr ps M s0 a l), a.size⟩ ∧
      accAddr ps M s0 a l + a.size ≤ 2 ^ 64
  mode : s0.readCell .mode = bodyMode

/-- `A'` extends `A`: more kernarg bytes, more accesses. -/
structure VLe (A A' : VAState) : Prop where
  kmax : A.kmax ≤ A'.kmax
  accs : ∀ a ∈ A.accs, a ∈ A'.accs

theorem VLe.refl (A : VAState) : VLe A A := ⟨Nat.le_refl _, fun _ h => h⟩

theorem VLe.trans {A B C : VAState} (h1 : VLe A B) (h2 : VLe B C) : VLe A C :=
  ⟨Nat.le_trans h1.kmax h2.kmax, fun a h => h2.accs a (h1.accs a h)⟩

theorem VBnd.of_le {ps : List Param} {L : Layout} {M : Bytes} {s0 : WaveState cfg}
    {A A' : VAState} (h : VBnd ps L M s0 A') (hle : VLe A A') : VBnd ps L M s0 A :=
  ⟨accessOk_sub h.karg (d := 0) rfl (by have := hle.kmax; omega),
    fun a ha => h.acc a (hle.accs a ha), h.mode⟩

/-! ## Facts of the byte model -/

theorem leBytes_shift (M : Bytes) (B x : Nat) :
    ∀ n, leBytes (fun y => M (B + y)) x n = leBytes M (B + x) n
  | 0 => rfl
  | n + 1 => by
    simp only [leBytes, leBytes_shift M B x n, Nat.add_assoc]

theorem foldl_laneWrite_congr {a a' : Nat → Nat} {size : Nat} {f g : Nat → Nat → BitVec 8} :
    ∀ (ls : List Nat) (N : Bytes), (∀ l ∈ ls, a l = a' l ∧ ∀ j < size, f l j = g l j) →
      ls.foldl (laneWrite a size f) N = ls.foldl (laneWrite a' size g) N
  | [], _, _ => rfl
  | l :: ls, N, h => by
    simp only [List.foldl_cons]
    have hl := h l (List.mem_cons_self ..)
    have e : laneWrite a size f N l = laneWrite a' size g N l := by
      funext x
      simp only [laneWrite, hl.1]
      split
      · rename_i hx
        exact hl.2 _ (by omega)
      · rfl
    rw [e]
    exact foldl_laneWrite_congr ls _ fun l' h' => h l' (List.mem_cons_of_mem _ h')

/-- **A per-lane store reads only the EXEC lanes below 32.** -/
theorem lstoreMem_congr {N : Bytes} {E : BitVec 64} {a a' : Nat → Nat} {size : Nat}
    {f g : Nat → Nat → BitVec 8}
    (h : ∀ l < 32, E.getLsbD l = true → a l = a' l ∧ ∀ j < size, f l j = g l j) :
    lstoreMem N E a size f = lstoreMem N E a' size g := by
  unfold lstoreMem
  refine foldl_laneWrite_congr _ N fun l hl => ?_
  obtain ⟨h1, h2⟩ := RjIsa.Verify.MachineMem.mem_lanesOf.1 hl
  exact h l h1 (by rw [← BitVec.testBit_toNat]; exact h2)

theorem signExtend_ofNat_small {x : Nat} (hx : x < 2 ^ 31) :
    (BitVec.ofNat 32 x).signExtend 64 = BitVec.ofNat 64 x := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_le]
    omega

theorem ofNat_mod32 (x : Nat) : BitVec.ofNat 32 (x % 2 ^ 32) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem width_storeVal {A : VAState} {R sz : Nat} {e : VExpr} (h : storeVal A R sz = some e)
    (hw : ∀ r x, A.vg r = some x → x.width = 32) : e.width = 8 * sz := by
  unfold storeVal at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, -, rfl⟩ := h
    rfl
  · exact hw _ _ h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    show z.width + y.width + x.width = _
    rw [hw _ _ hx, hw _ _ hy, hw _ _ hz]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, z, hz, u, hu, rfl⟩ := h
    show u.width + z.width + y.width + x.width = _
    rw [hw _ _ hx, hw _ _ hy, hw _ _ hz, hw _ _ hu]
  · cases h

/-! ## Sources -/

theorem sg_karg {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : VAState}
    {t : WaveState cfg} {Mt : Bytes} (hR : VRel ps M s0 A t Mt) {j o : Nat}
    (h : A.sg j = .karg o) : t.readCell (.sgpr j) = wordOf M ((kernAddr s0).toNat + o) := by
  have := hR.sg j
  rw [h] at this
  exact this

theorem srcE_eval {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : VAState}
    {t : WaveState cfg} {Mt : Bytes} (hR : VRel ps M s0 A t Mt) {a : SrcK} {e : VExpr}
    (h : srcE ps A a = some e) :
    e.width = 32 ∧ ∀ l < 32, srcV t a l = BitVec.ofNat 32 (e.eval (venv ps M s0 l)) := by
  cases a with
  | vgpr r => exact hR.vg r e h
  | sgpr j =>
    simp only [srcE] at h
    split at h
    · rename_i o hj
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨rfl, fun l _ => ?_⟩
      rw [srcV_sgpr, sg_karg hR hj]
      simp only [eval, venv, paramAt_spec hi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · cases h
  | const v =>
    simp only [srcE, Option.some.injEq] at h
    subst h
    refine ⟨rfl, fun l _ => ?_⟩
    simp only [srcV_const, eval, ofNat_mod32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | execLo => simp [srcE] at h

/-- The source of a `v_lshlrev_b32` by a constant is that constant. -/
theorem srcV_const' {t : WaveState cfg} {a : SrcK} {l : Nat} :
    ∀ v, a = .const v → srcV t a l = v := by
  intro v h; subst h; rfl

/-! ## The waves after the steps -/

theorem cellAfter_loadW_other (f : Bytes) (D : Nat) (A : BitVec 64) {x : Cell}
    (hx : ∀ j, x ≠ .sgpr j) (v : BitVec 32) : ∀ cnt, cellAfter x (loadW f D cnt A) v = v
  | 0 => rfl
  | cnt + 1 => by
    have e : loadW f D (cnt + 1) A = loadW f D cnt A ++
        [Operand.Write.word (.sgpr (D + cnt)) (wordOf f (A.toNat + 4 * cnt))] := by
      simp [loadW, List.range_succ]
    rw [e, cellAfter_append, cellAfter_loadW_other f D A hx v cnt]
    simp [Operand.Write.word, Ne.symm (hx (D + cnt))]

theorem vrel_postW_nil {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : VAState}
    {t : WaveState cfg} {Mt : Bytes} (hR : VRel ps M s0 A t Mt) (n : Nat)
    (g : Option WaitTarget) : VRel ps M s0 A (postW t [] n g) Mt := by
  refine ⟨?_, ?_, fun j => ?_, fun r e he => ?_, hR.mem⟩
  · rw [RjLLVM.Fill.execOf_postW' t n g plainW_nil, hR.exec]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact hR.mode
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact hR.sg j
  · refine ⟨(hR.vg r e he).1, fun l hl => ?_⟩
    rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact (hR.vg r e he).2 l hl

theorem vrel_issue_nil {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : VAState}
    {t : WaveState cfg} {Mt : Bytes} (hR : VRel ps M s0 A t Mt) (n : Nat) :
    VRel ps M s0 A (issuePost t [] n) Mt :=
  vrel_postW_nil hR n none

theorem setV_spec {A A' : VAState} {D : Nat} {e : VExpr} (h : A.setV D e = some A') :
    D < 1024 ∧ e.width = 32 ∧ A' = { A with vg := fun r => if r = D then some e else A.vg r } := by
  unfold VAState.setV at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc.1, hc.2, rfl⟩
  · cases h

/-- A VALU write of `F` into `v[D]` on the EXEC lanes. -/
theorem vrel_vW {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A A' : VAState}
    {t : WaveState cfg} {Mt : Bytes} (hR : VRel ps M s0 A t Mt)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) {D : Nat} {e : VExpr}
    (hA : A.setV D e = some A')
    {F : Nat → BitVec 32} (hF : ∀ l < 32, F l = BitVec.ofNat 32 (e.eval (venv ps M s0 l)))
    (n : Nat) (g : Option WaitTarget) :
    VRel ps M s0 A'
      (postW t (RjIsa.Logic.Examples.Cdna5.vWrites D (execOf t) F (List.range 32)) n g) Mt := by
  obtain ⟨hD, hw, rfl⟩ := setV_spec hA
  refine ⟨?_, ?_, fun j => ?_, fun r e' he => ?_, hR.mem⟩
  · rw [RjLLVM.Fill.execOf_postW' t n g (plainW_vWrites_range hD _ _), hR.exec]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
      cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.mode
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
      cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.sg j
  · simp only at he
    by_cases hr : r = D
    · subst hr
      simp only [ite_true, Option.some.injEq] at he
      subst he
      refine ⟨hw, fun l hl => ?_⟩
      rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
        cellAfter_vWrites_range _ _ _ _ _ hD, hR.exec, ite_eq_left ⟨rfl, hl, hex l hl⟩]
      exact hF l hl
    · rw [ite_eq_right hr] at he
      refine ⟨(hR.vg r e' he).1, fun l hl => ?_⟩
      rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
        cellAfter_vWrites_range _ _ _ _ _ hD, hR.exec, ite_eq_right (fun h => hr h.1.symm)]
      exact (hR.vg r e' he).2 l hl

/-- The VALU writes of a VOPD pair. -/
theorem vrel_vW2 {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A A1 A2 : VAState}
    {t : WaveState cfg} {Mt : Bytes} (hR : VRel ps M s0 A t Mt)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) {D1 D2 : Nat} {e1 e2 : VExpr}
    (hA1 : A.setV D1 e1 = some A1) (hA2 : A1.setV D2 e2 = some A2)
    {F1 F2 : Nat → BitVec 32}
    (hF1 : ∀ l < 32, F1 l = BitVec.ofNat 32 (e1.eval (venv ps M s0 l)))
    (hF2 : ∀ l < 32, F2 l = BitVec.ofNat 32 (e2.eval (venv ps M s0 l))) (n : Nat)
    (g : Option WaitTarget) :
    VRel ps M s0 A2
      (postW t (RjIsa.Logic.Examples.Cdna5.vWrites D1 (execOf t) F1 (List.range 32) ++
        RjIsa.Logic.Examples.Cdna5.vWrites D2 (execOf t) F2 (List.range 32)) n g) Mt := by
  obtain ⟨hD1, hw1, rfl⟩ := setV_spec hA1
  obtain ⟨hD2, hw2, rfl⟩ := setV_spec hA2
  refine ⟨?_, ?_, fun j => ?_, fun r e' he => ?_, hR.mem⟩
  · rw [RjLLVM.Fill.execOf_postW' t n g
      (plainW_append (plainW_vWrites_range hD1 _ _) (plainW_vWrites_range hD2 _ _)), hR.exec]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_append,
      cellAfter_vWrites_other _ _ _ (by simp), cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.mode
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_append,
      cellAfter_vWrites_other _ _ _ (by simp), cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.sg j
  · simp only at he
    have hc : ∀ l < 32, (postW t (RjIsa.Logic.Examples.Cdna5.vWrites D1 (execOf t) F1
        (List.range 32) ++ RjIsa.Logic.Examples.Cdna5.vWrites D2 (execOf t) F2 (List.range 32))
        n g).readCell (.vgpr r l) = if r = D2 then F2 l else if r = D1 then F1 l else
          t.readCell (.vgpr r l) := by
      intro l hl
      rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_append,
        cellAfter_vWrites_range _ _ _ _ _ hD1, cellAfter_vWrites_range _ _ _ _ _ hD2, hR.exec]
      by_cases h2 : r = D2
      · subst h2; simp [hl, hex l hl]
      · by_cases h1 : r = D1
        · subst h1; simp [h2, hl, hex l hl, Ne.symm h2]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    by_cases h2 : r = D2
    · subst h2
      simp only [ite_true, Option.some.injEq] at he
      subst he
      exact ⟨hw2, fun l hl => by rw [hc l hl, if_pos rfl]; exact hF2 l hl⟩
    · rw [ite_eq_right h2] at he
      by_cases h1 : r = D1
      · subst h1
        simp only [ite_true, Option.some.injEq] at he
        subst he
        exact ⟨hw1, fun l hl => by rw [hc l hl, if_neg h2, if_pos rfl]; exact hF1 l hl⟩
      · rw [ite_eq_right h1] at he
        exact ⟨(hR.vg r e' he).1, fun l hl => by
          rw [hc l hl, if_neg h2, if_neg h1]; exact (hR.vg r e' he).2 l hl⟩

/-- `s_load` of `cnt` kernarg dwords at byte offset `off` into `s[D ..]`. -/
theorem vrel_sload {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : VAState}
    {t : WaveState cfg} (hR : VRel ps M s0 A t M) {D cnt S off n : Nat} (hD : D + cnt ≤ 128)
    (hA : (sA S (off : Int) (Operand.readLoc t)).toNat = (kernAddr s0).toNat + off) :
    VRel ps M s0 { A with
        sg := fun j => if D ≤ j ∧ j < D + cnt then .karg (off + 4 * (j - D)) else A.sg j,
        kmax := max A.kmax (off + 4 * cnt) }
      (issuePost t (loadW M D cnt (sA S (off : Int) (Operand.readLoc t))) n) M := by
  have hinb : ∀ i < cnt, (Cell.sgpr (D + i)).InBounds cfg := fun i hi =>
    RjLLVM.Add3Kernel.sgpr_inb (by omega)
  refine ⟨?_, ?_, fun j => ?_, fun r e he => ?_, hR.mem⟩
  · rw [execOf_post' n (plainW_loadW M _ hinb), hR.exec]
  · rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_loadW_other _ _ _ (by simp)]
    exact hR.mode
  · rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), RjLLVM.Add3Kernel.cellAfter_loadW_sgpr]
    show SVOk ps M s0 (if D ≤ j ∧ j < D + cnt then _ else _) _
    by_cases hj : D ≤ j ∧ j < D + cnt
    · have hinbj : (Cell.sgpr j).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
      simp only [hj, hinbj, and_self, ↓reduceIte, SVOk, hA, Nat.add_assoc]
    · have hn : ¬ (D ≤ j ∧ j < D + cnt ∧ (Cell.sgpr j).InBounds cfg) := fun h => hj ⟨h.1, h.2.1⟩
      simp only [hn, hj, ↓reduceIte]
      exact hR.sg j
  · refine ⟨(hR.vg r e he).1, fun l hl => ?_⟩
    rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_loadW_vgpr]
    exact (hR.vg r e he).2 l hl

/-! ## Lane addresses -/

theorem laneAcc_spec {ps : List Param} {A : VAState} {S V sz p st : Nat}
    (h : laneAcc ps A S V sz = some (p, st)) :
    ∃ ev o, A.vg V = some ev ∧ laneStride? ev = some st ∧ A.sg S = .karg o ∧
      A.sg (S + 1) = .karg (o + 4) ∧ paramAt ps .ptr o = some p ∧
      0 < sz ∧ sz ≤ st ∧ st * 31 < 2 ^ 31 := by
  simp only [laneAcc, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ev, hv, st', hst, p', hp, h⟩ := h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [laneAcc.ptrAt'] at hp
    split at hp
    · rename_i o o' e1 e2
      split at hp
      · rename_i ho
        subst ho
        exact ⟨ev, o, hv, hst, e1, e2, hp, hc⟩
      · cases hp
    · cases hp
  · cases h

/-- **The lane address of a memory access** of the analysis: `argPtr p + st * l + off`. -/
theorem laneAddr_acc {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : VAState}
    {t : WaveState cfg} {Mt : Bytes} {S V sz p st off : Nat} (hR : VRel ps M s0 A t Mt)
    (h : laneAcc ps A S V sz = some (p, st)) {l : Nat} (hl : l < 32)
    (hfit : (argPtr ps M s0 p).toNat + st * l + off < 2 ^ 64) :
    (laneAddr t S V 1 (VTI.io off) l).toNat = (argPtr ps M s0 p).toNat + st * l + off := by
  obtain ⟨ev, o, hv, hst, e1, e2, hp, -, -, h31⟩ := laneAcc_spec h
  have hS := sg_karg hR e1
  have hS1 := sg_karg hR e2
  have hk := paramAt_spec hp
  have hsl : st * l < 2 ^ 31 := by
    have : st * l ≤ st * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨-, hvv⟩ := hR.vg V ev hv
  have hval : t.readCell (.vgpr V l) = BitVec.ofNat 32 (st * l) := by
    rw [hvv l hl, eval_laneStride _ hst (by simp only [venv]; omega)]
    rfl
  have e : laneAddr t S V 1 (VTI.io off) l =
      argPtr ps M s0 p + BitVec.ofNat 64 (st * l) * BitVec.ofNat 64 1 + BitVec.ofNat 64 off := by
    simp only [laneAddr, argPtr, hk, hS, hS1, hval, signExtend_ofNat_small hsl, Nat.add_assoc]
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hA := (argPtr ps M s0 p).isLt
  rw [Nat.mod_eq_of_lt (show st * l < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by omega),
    Nat.mul_one, Nat.mod_eq_of_lt (show st * l < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (argPtr ps M s0 p).toNat + st * l < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega), Nat.mod_eq_of_lt hfit]

theorem laneAsc_acc {E : BitVec 64} {a : Nat → Nat} {B st off sz : Nat}
    (ha : ∀ l < 32, a l = B + st * l + off) (h0 : 0 < sz) (hs : sz ≤ st) : LaneAsc E a sz := by
  intro q l hql hl _ _
  rw [ha q (by omega), ha l hl]
  have h1 : st * (q + 1) ≤ st * l := Nat.mul_le_mul_left _ hql
  have h2 : st * (q + 1) = st * q + st := Nat.mul_succ _ _
  refine ⟨by omega, fun he => ?_⟩
  rcases Nat.lt_or_ge (q + 1) l with h3 | h3
  · have h4 : st * (q + 2) ≤ st * l := Nat.mul_le_mul_left _ h3
    have h5 : st * (q + 2) = st * q + st + st := by rw [Nat.mul_succ, h2]
    omega
  · omega

/-! ## One step -/

theorem step_le {ps : List Param} {i : VTI} {A A' : VAState} (h : A.step ps i = some A') :
    VLe A A' := by
  have hset : ∀ {B : VAState} {D : Nat} {e : VExpr} {B' : VAState}, B.setV D e = some B' →
      B'.kmax = B.kmax ∧ B'.accs = B.accs := fun h => by
    obtain ⟨-, -, rfl⟩ := setV_spec h; exact ⟨rfl, rfl⟩
  cases i with
  | ti i =>
    cases i with
    | sload cls n D cnt S off =>
      simp only [VAState.step] at h
      split at h
      · split at h
        · cases h; exact ⟨Nat.le_max_left _ _, fun _ h => h⟩
        · cases h
      · cases h
    | wait cls n imm =>
      simp only [VAState.step] at h
      split at h
      · cases h; exact VLe.refl _
      · cases h
    | nop cls n =>
      simp only [VAState.step, Option.some.injEq] at h
      subst h; exact VLe.refl _
    | vmov n D a =>
      simp only [VAState.step] at h
      obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := hset h
      exact ⟨h1 ▸ Nat.le_refl _, fun a ha => h2 ▸ ha⟩
    | vbin op n D a c =>
      cases op with
      | bin o =>
        simp only [VAState.step] at h
        split at h
        · obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨h1, h2⟩ := hset h
          exact ⟨h1 ▸ Nat.le_refl _, fun a ha => h2 ▸ ha⟩
        · cases h
      | dual x y DY aY cY =>
        simp only [VAState.step] at h
        split at h
        · split at h
          · obtain ⟨A1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨k1, a1⟩ := hset h1
            obtain ⟨k2, a2⟩ := hset h2
            exact ⟨by rw [k2, k1]; exact Nat.le_refl _, fun a ha => by rw [a2, a1]; exact ha⟩
          · cases h
        · cases h
      | un o => simp [VAState.step] at h
      | s o => simp [VAState.step] at h
    | smov _ _ => simp [VAState.step] at h
    | vtern _ _ _ _ _ _ => simp [VAState.step] at h
    | lload _ _ _ _ => simp [VAState.step] at h
    | lstore _ _ _ _ => simp [VAState.step] at h
    | bload _ _ _ _ _ => simp [VAState.step] at h
    | bstore _ _ _ _ _ => simp [VAState.step] at h
  | gload n D S V sz off =>
    simp only [VAState.step] at h
    split at h
    · obtain ⟨⟨p, st⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨k1, -⟩ := hset h1
      exact ⟨by rw [k1]; exact Nat.le_refl _, fun a ha => List.mem_append_left _ ha⟩
    · cases h
  | gstore n S V R sz off =>
    simp only [VAState.step] at h
    obtain ⟨⟨p, st⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
      exact ⟨Nat.le_refl _, fun a ha => List.mem_append_left _ ha⟩
    · cases h
  | pkmax n D a c =>
    simp only [VAState.step] at h
    split at h
    · split at h
      · obtain ⟨h1, h2⟩ := hset h
        exact ⟨h1 ▸ Nat.le_refl _, fun a ha => h2 ▸ ha⟩
      · cases h
    · cases h
  | cvtu16 n D a =>
    simp only [VAState.step] at h
    obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨h1, h2⟩ := hset h
      exact ⟨h1 ▸ Nat.le_refl _, fun a ha => h2 ▸ ha⟩
    · cases h
  | cvtbyte N n D a =>
    simp only [VAState.step] at h
    obtain ⟨e, -, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨h1, h2⟩ := hset h
      exact ⟨h1 ▸ Nat.le_refl _, fun a ha => h2 ▸ ha⟩
    · cases h

theorem run_le {ps : List Param} : ∀ (P : List VTI) {A Af : VAState}, A.run ps P = some Af →
    VLe A Af
  | [], A, Af, h => by
    simp only [VAState.run, Option.some.injEq] at h
    subst h; exact VLe.refl _
  | i :: P, A, Af, h => by
    simp only [VAState.run] at h
    split at h
    · rename_i A' hA'
      exact (step_le hA').trans (run_le P h)
    · cases h

/-! ## The memory steps -/

theorem vrel_accs {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : VAState}
    {t : WaveState cfg} {Mt : Bytes} (hR : VRel ps M s0 A t Mt) (x : List VAcc) :
    VRel ps M s0 { A with accs := x } t Mt :=
  ⟨hR.exec, hR.mode, hR.sg, hR.vg, hR.mem⟩

theorem stMem_nil (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (N : Bytes) :
    stMem ps M s0 [] N = N := rfl

theorem stMem_snoc (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (xs : List VStore)
    (x : VStore) (N : Bytes) : stMem ps M s0 (xs ++ [x]) N = stStep ps M s0 (stMem ps M s0 xs N) x := by
  simp [stMem, List.foldl_append]

/-- The run-time requirement and the lane addresses of a memory access of the analysis. -/
theorem acc_pre {ps : List Param} {L : Layout} {M : Bytes} {s0 : WaveState cfg} {A : VAState}
    {t : WaveState cfg} {Mt : Bytes} {S V sz p st off : Nat} {kd : AccKind}
    (hR : VRel ps M s0 A t Mt) (h : laneAcc ps A S V sz = some (p, st))
    (hB : ∀ l < 32, AccessOk L ⟨accKind kd, BitVec.ofNat 64
        (accAddr ps M s0 ⟨p, kd, st, off, sz⟩ l), sz⟩ ∧
      accAddr ps M s0 ⟨p, kd, st, off, sz⟩ l + sz ≤ 2 ^ 64) :
    (∀ l < 32, laneAddrs t S V 1 (VTI.io off) l = (argPtr ps M s0 p).toNat + st * l + off) ∧
    LaneAsc (execOf t) (laneAddrs t S V 1 (VTI.io off)) sz ∧
    ∀ l < 32, (execOf t).getLsbD l = true →
      AccessOk L ⟨accKind kd, laneAddr t S V 1 (VTI.io off) l, sz⟩ := by
  obtain ⟨-, -, -, -, -, -, -, h0, hs, -⟩ := laneAcc_spec h
  have ha : ∀ l < 32, laneAddrs t S V 1 (VTI.io off) l = (argPtr ps M s0 p).toNat + st * l + off :=
    fun l hl => laneAddr_acc hR h hl (by have := (hB l hl).2; simp only [accAddr] at this; omega)
  refine ⟨ha, laneAsc_acc ha h0 hs, fun l hl _ => ?_⟩
  have e : laneAddr t S V 1 (VTI.io off) l =
      BitVec.ofNat 64 (accAddr ps M s0 ⟨p, kd, st, off, sz⟩ l) := by
    apply BitVec.eq_of_toNat_eq
    have := (hB l hl).2
    simp only [accAddr] at this ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ha l hl
  rw [e]
  exact (hB l hl).1

/-! ## One step is sound -/

theorem vstep_sound {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {L : Layout}
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) {i : VTI} {A A' : VAState}
    {t : WaveState cfg} {Mt : Bytes} (h : A.step ps i = some A') (hR : VRel ps M s0 A t Mt)
    (hB : VBnd ps L M s0 A') :
    i.Pre {} L t ∧ VRel ps M s0 A' (i.wave t Mt) (i.mem t Mt) := by
  have hw : ∀ r x, A.vg r = some x → x.width = 32 := fun r x hx => (hR.vg r x hx).1
  cases i with
  | ti i =>
    cases i with
    | sload cls n D cnt S off =>
      simp only [VAState.step] at h
      split at h
      · rename_i e1 e2
        split at h
        · rename_i hc
          cases h
          have hM : Mt = M := by rw [hR.mem, hc.2.2.2]; rfl
          subst hM
          have h0 : t.readCell (.sgpr S) = s0.readCell (.sgpr 0) := by
            have := hR.sg S; rw [e1] at this; exact this
          have h1 : t.readCell (.sgpr (S + 1)) = s0.readCell (.sgpr 1) := by
            have := hR.sg (S + 1); rw [e2] at this; exact this
          have hk := hB.karg.1
          have hkm : off + 4 * cnt ≤ max A.kmax (off + 4 * cnt) := Nat.le_max_right _ _
          have hk' : (kernAddr s0).toNat + max A.kmax (off + 4 * cnt) ≤ 2 ^ 64 := hk
          have hA := sA_toNat h0 h1 hc.1 (by omega)
          exact ⟨accessOk_sub hB.karg hA (by simpa using hkm), vrel_sload hR hc.2.2.1 hA⟩
        · cases h
      · cases h
    | wait cls n imm =>
      simp only [VAState.step] at h
      split at h
      · rename_i hs
        cases h
        exact ⟨hs, vrel_postW_nil hR n (some (waitT cls imm))⟩
      · cases h
    | nop cls n =>
      simp only [VAState.step, Option.some.injEq] at h
      subst h
      exact ⟨trivial, vrel_postW_nil hR n none⟩
    | vmov n D a =>
      simp only [VAState.step] at h
      obtain ⟨e, he, hA⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨-, hv⟩ := srcE_eval hR he
      exact ⟨trivial, vrel_vW hR hex hA (fun l hl => hv l hl) n none⟩
    | vbin op n D a c =>
      cases op with
      | bin o =>
        simp only [VAState.step] at h
        split at h
        · rename_i ea ec ha hc
          obtain ⟨e, he, hA⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨wa, va⟩ := srcE_eval hR ha
          obtain ⟨wc, vc⟩ := srcE_eval hR hc
          dsimp only [VTI.wave, VTI.mem, TI.wave, TI.mem, VOp.W, wBinary]
          refine ⟨trivial, vrel_vW hR hex hA (fun l hl => ?_) n none⟩
          exact binE_eval _ he wc wa (va l hl) (vc l hl) (fun v hv => srcV_const' v hv)
        · cases h
      | dual x y DY aY cY =>
        simp only [VAState.step] at h
        split at h
        · rename_i a1 c1 a2 c2 ha1 hc1 ha2 hc2
          split at h
          · rename_i e1 e2 he1 he2
            obtain ⟨A1, hA1, hA2⟩ := Option.bind_eq_some_iff.mp h
            obtain ⟨wa1, va1⟩ := srcE_eval hR ha1
            obtain ⟨wc1, vc1⟩ := srcE_eval hR hc1
            obtain ⟨wa2, va2⟩ := srcE_eval hR ha2
            obtain ⟨wc2, vc2⟩ := srcE_eval hR hc2
            dsimp only [VTI.wave, VTI.mem, TI.wave, TI.mem, VOp.W, Target.Dual.wDual, wBinary]
            refine ⟨trivial, vrel_vW2 hR hex hA1 hA2 (fun l hl => ?_) (fun l hl => ?_) n none⟩
            · exact dualE_eval _ he1 wc1 wa1 (va1 l hl) (vc1 l hl) (fun v hv => srcV_const' v hv)
            · exact dualE_eval _ he2 wc2 wa2 (va2 l hl) (vc2 l hl) (fun v hv => srcV_const' v hv)
          · cases h
        · cases h
      | un o => simp [VAState.step] at h
      | s o => simp [VAState.step] at h
    | smov _ _ => simp [VAState.step] at h
    | vtern _ _ _ _ _ _ => simp [VAState.step] at h
    | lload _ _ _ _ => simp [VAState.step] at h
    | lstore _ _ _ _ => simp [VAState.step] at h
    | bload _ _ _ _ _ => simp [VAState.step] at h
    | bstore _ _ _ _ _ => simp [VAState.step] at h
  | gload n D S V sz off =>
    simp only [VAState.step] at h
    split at h
    · rename_i hst
      obtain ⟨⟨p, st⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A1, hA1, rfl⟩ := Option.map_eq_some_iff.mp h
      have hM : Mt = M := by rw [hR.mem, hst]; rfl
      subst hM
      have hacc := hB.acc ⟨p, .read, st, off, sz⟩ (List.mem_append_right _ (List.mem_singleton_self _))
      obtain ⟨ha, hasc, hok⟩ := acc_pre (kd := .read) hR hp hacc
      refine ⟨⟨hasc, hok⟩, vrel_accs (vrel_vW hR hex hA1 (fun l hl => ?_) n none) _⟩
      simp only [ldVal, ha l hl]
      rw [eval, eval_ldN, ofNat_mod32]
      simp only [venv, leBytes_shift, Nat.add_assoc]
    · cases h
  | gstore n S V R sz off =>
    simp only [VAState.step] at h
    obtain ⟨⟨p, st⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    case isFalse => cases h
    cases h
    have hacc := hB.acc ⟨p, .write, st, off, sz⟩ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨ha, hasc, hok⟩ := acc_pre (kd := .write) hR hp hacc
    refine ⟨⟨hasc, hok⟩, ⟨?_, ?_, fun j => ?_, fun r e' he' => ?_, ?_⟩⟩
    · rw [VTI.wave, execOf_post' n plainW_nil, hR.exec]
    · rw [VTI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
      exact hR.mode
    · rw [VTI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
      exact hR.sg j
    · refine ⟨(hR.vg r e' he').1, fun l hl => ?_⟩
      rw [VTI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
      exact (hR.vg r e' he').2 l hl
    · show lstoreMem Mt (execOf t) (laneAddrs t S V 1 (VTI.io off)) sz (laneByte t R) =
        stMem ps M s0 (A.stores ++ [⟨p, st, off, e⟩]) M
      rw [stMem_snoc, ← hR.mem, stStep, hR.exec]
      have hsz : (⟨p, st, off, e⟩ : VStore).size = sz := by
        show e.width / 8 = sz
        rw [width_storeVal he hw]; omega
      rw [hsz]
      refine lstoreMem_congr fun l hl _ => ⟨ha l hl, fun j hj => ?_⟩
      obtain ⟨x, hx, hb⟩ := storeVal_byte (venv ps M s0 l) he hw hj
      obtain ⟨wx, vx⟩ := hR.vg _ x hx
      simp only [stBytes, laneByte, hb, vx l hl, ofNat_toNat_eval _ wx, Nat.shiftRight_eq_div_pow]
      apply BitVec.eq_of_toNat_eq
      simp
  | pkmax n D a c =>
    simp only [VAState.step] at h
    split at h
    · rename_i ea ec ha hc
      split at h
      · rename_i hwd
        obtain ⟨wa, va⟩ := srcE_eval hR ha
        obtain ⟨wc, vc⟩ := srcE_eval hR hc
        refine ⟨trivial, vrel_vW hR hex h (fun l hl => ?_) n none⟩
        rw [va l hl, vc l hl]
        exact pkMaxLane_eval _ wa wc
      · cases h
    · cases h
  | cvtu16 n D a =>
    simp only [VAState.step] at h
    obtain ⟨ea, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨wa, va⟩ := srcE_eval hR ha
      refine ⟨trivial, vrel_vW hR hex h (fun l hl => ?_) n none⟩
      rw [va l hl]
      exact cvtU16Lane_eval _ wa
    · cases h
  | cvtbyte N n D a =>
    simp only [VAState.step] at h
    obtain ⟨ea, ha, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨wa, va⟩ := srcE_eval hR ha
      refine ⟨hR.mode.trans hB.mode, vrel_vW hR hex h (fun l hl => ?_) n none⟩
      rw [va l hl]
      exact f32Byte_eval _ wa N
    · cases h

/-! ## The run -/

/-- **The analysis is sound.** -/
theorem vrun_sound {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {L : Layout}
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) :
    ∀ (P : List VTI) {A Af : VAState} {t : WaveState cfg} {Mt : Bytes}, A.run ps P = some Af →
      VRel ps M s0 A t Mt → VBnd ps L M s0 Af →
      VTPre {} L P (t, Mt) ∧ VRel ps M s0 Af (vtrun P (t, Mt)).1 (vtrun P (t, Mt)).2
  | [], A, Af, t, Mt, h, hR, _ => by
    simp only [VAState.run, Option.some.injEq] at h
    subst h
    exact ⟨trivial, hR⟩
  | i :: P, A, Af, t, Mt, h, hR, hB => by
    simp only [VAState.run] at h
    split at h
    · rename_i A' hA'
      have hB' : VBnd ps L M s0 A' := hB.of_le (run_le P h)
      obtain ⟨hpre, hR'⟩ := vstep_sound hex hA' hR hB'
      obtain ⟨hT, hR''⟩ := vrun_sound hex P h hR' hB
      exact ⟨⟨hpre, hT⟩, hR''⟩
    · cases h

end RjLLVM.Gen.Vec.Target
