-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Analyze

/-!
# The vector class, target side: the values of the abstract interpretation

The `VExpr`s that `VAState.step` builds have the values that the machine computes:

* `eval_ldN`, `eval_zext_ldN`: a load of `sz ≤ 4` bytes is `leBytes` of the bytes (`ldVal`);
* `eval_laneStride`: `laneStride? e = some st` makes `e` the value `st * lane`;
* `pkMaxLane_eval`, `cvtU16Lane_eval`, `f32Byte_eval`, `binE_eval`, `dualE_eval`: the lane
  functions of the VALU operations are the values of their expressions;
* `storeVal_byte`: byte `j` of a stored value is byte `j % 4` of VGPR `R + j / 4`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Vec.Target

open RjLLVM.Gen.Vec RjLLVM.Gen.Vec.VExpr
open RjIsa RjIsa.Logic.Cdna5.Auto
open RjLLVM.Gen.Target (BOp DOp)

/-! ## Loads -/

theorem width_ldN (p s o : Nat) : ∀ n, (ldN p s o n).width = 8 * n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show 8 + (ldN p s o (n + 1)).width = _
    rw [width_ldN p s o (n + 1)]
    omega

theorem leBytes_lt (g : Nat → BitVec 8) (x : Nat) : ∀ n, leBytes g x n < 2 ^ (8 * n)
  | 0 => by simp [leBytes]
  | n + 1 => by
    have ih := leBytes_lt g x n
    have hg := (g (x + n)).isLt
    simp only [leBytes]
    rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]
    have : (g (x + n)).toNat * 2 ^ (8 * n) ≤ (2 ^ 8 - 1) * 2 ^ (8 * n) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (2 ^ 8 - 1) * 2 ^ (8 * n) + 2 ^ (8 * n) = 2 ^ (8 * n) * 2 ^ 8 := by
      rw [Nat.mul_comm (2 ^ (8 * n)), ← Nat.succ_mul]
    omega

/-- **A load of `n` bytes** is the little-endian value of the bytes of the environment. -/
theorem eval_ldN (ρ : VEnv) (p s o : Nat) :
    ∀ n, (ldN p s o n).eval ρ = leBytes (ρ.mem p) (s * ρ.lane + o) n
  | 0 => rfl
  | 1 => by simp [ldN, eval, leBytes]
  | n + 2 => by
    show (ld p s (o + (n + 1))).eval ρ * 2 ^ (ldN p s o (n + 1)).width +
      (ldN p s o (n + 1)).eval ρ = _
    rw [width_ldN, eval_ldN ρ p s o (n + 1)]
    simp only [eval, leBytes, Nat.add_assoc]
    omega

theorem eval_zext_ldN (ρ : VEnv) (p s o : Nat) {n : Nat} (hn : n ≤ 4) :
    (zext 32 (ldN p s o n)).eval ρ = leBytes (ρ.mem p) (s * ρ.lane + o) n := by
  simp only [eval]
  rw [eval_ldN, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (leBytes_lt _ _ n) (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## Lane strides -/

theorem width_of_laneStride : ∀ {e : VExpr} {st : Nat}, laneStride? e = some st → e.width = 32
  | .lane, _, _ => rfl
  | .shl a k, st, h => by
    simp only [laneStride?, Option.map_eq_some_iff] at h
    obtain ⟨st', h', -⟩ := h
    exact width_of_laneStride (e := a) h'
  | .ld .., _, h | .arg _, _, h | .const .., _, h | .concat .., _, h | .slice .., _, h
  | .zext .., _, h | .sext .., _, h | .bin .., _, h | .not _, _, h | .lshr .., _, h
  | .ashr .., _, h | .ucvtF32 _, _, h => by simp [laneStride?] at h

/-- **`laneStride? e = some st` makes `e` the value `st * lane`** (below `2 ^ 32`). -/
theorem eval_laneStride (ρ : VEnv) : ∀ {e : VExpr} {st : Nat}, laneStride? e = some st →
    st * ρ.lane < 2 ^ 32 → e.eval ρ = st * ρ.lane
  | .lane, st, h, hb => by
    simp only [laneStride?, Option.some.injEq] at h
    subst h
    simp only [eval, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  | .shl a k, st, h, hb => by
    simp only [laneStride?, Option.map_eq_some_iff] at h
    obtain ⟨st', h', rfl⟩ := h
    have hw := width_of_laneStride h'
    have hle : st' * ρ.lane ≤ st' * 2 ^ k * ρ.lane := by
      rw [Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have ih := eval_laneStride ρ h' (by omega)
    simp only [eval, hw, ih, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show st' * ρ.lane < 2 ^ 32 by omega), Nat.shiftLeft_eq,
      Nat.mul_right_comm, Nat.mod_eq_of_lt hb]
  | .ld .., _, h, _ | .arg _, _, h, _ | .const .., _, h, _ | .concat .., _, h, _
  | .slice .., _, h, _ | .zext .., _, h, _ | .sext .., _, h, _ | .bin .., _, h, _
  | .not _, _, h, _ | .lshr .., _, h, _ | .ashr .., _, h, _ | .ucvtF32 _, _, h, _ => by
    simp [laneStride?] at h

/-! ## The VALU operations -/

theorem ofNat_toNat_eval (ρ : VEnv) {e : VExpr} (hw : e.width = 32) :
    (BitVec.ofNat 32 (e.eval ρ)).toNat = e.eval ρ := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (hw ▸ eval_lt ρ e)

theorem extractLsb'_ofNat (v lo : Nat) :
    (BitVec.ofNat 32 v).extractLsb' lo 16 = BitVec.ofNat 16 (v % 2 ^ 32 / 2 ^ lo % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

/-- **`v_pk_max_i16` is `pkBin .smax`.** -/
theorem pkMaxLane_eval (ρ : VEnv) {a c : VExpr} (ha : a.width = 32) (hc : c.width = 32) :
    pkMaxLane (BitVec.ofNat 32 (a.eval ρ)) (BitVec.ofNat 32 (c.eval ρ)) =
      BitVec.ofNat 32 ((pkBin .smax a c).eval ρ) := by
  have la := ha ▸ eval_lt ρ a
  have lc := hc ▸ eval_lt ρ c
  apply BitVec.eq_of_toNat_eq
  simp only [pkMaxLane, pkBin, eval, width, extractLsb'_ofNat, BitVec.toNat_append,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt la, Nat.mod_eq_of_lt lc, Nat.pow_zero, Nat.div_one,
    Nat.shiftLeft_eq]
  generalize (VBin.f VBin.smax (BitVec.ofNat 16 (a.eval ρ / 2 ^ 16 % 2 ^ 16))
    (BitVec.ofNat 16 (c.eval ρ / 2 ^ 16 % 2 ^ 16))) = x
  generalize (VBin.f VBin.smax (BitVec.ofNat 16 (a.eval ρ % 2 ^ 16))
    (BitVec.ofNat 16 (c.eval ρ % 2 ^ 16))) = y
  have hx := x.isLt
  have hy := y.isLt
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- **`v_cvt_u32_u16` of `.l` is the zero-extended low half.** -/
theorem cvtU16Lane_eval (ρ : VEnv) {a : VExpr} (ha : a.width = 32) :
    cvtU16Lane (BitVec.ofNat 32 (a.eval ρ)) = BitVec.ofNat 32 ((zext 32 (slice 0 16 a)).eval ρ) := by
  have la := ha ▸ eval_lt ρ a
  apply BitVec.eq_of_toNat_eq
  simp only [cvtU16Lane, extractLsb'_ofNat, eval, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt la, Nat.pow_zero, Nat.div_one]
  have : a.eval ρ % 2 ^ 16 < 2 ^ 32 := by omega
  rw [Nat.mod_mod, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt this]

/-- **`v_cvt_f32_ubyteN` under `bodyMode` is `ucvtF32` of byte `N`.** -/
theorem f32Byte_eval (ρ : VEnv) {a : VExpr} (ha : a.width = 32) (N : Nat) :
    f32Byte N (BitVec.ofNat 32 (a.eval ρ)) = BitVec.ofNat 32 ((ucvtF32 (slice (8 * N) 8 a)).eval ρ) := by
  simp only [f32Byte, eval, ofNat_toNat_eval ρ ha]
  apply BitVec.eq_of_toNat_eq
  simp

theorem shl_eq_mod (y v : BitVec 32) : y <<< (v &&& 31) = y <<< (v.toNat % 32) := by
  rw [BitVec.shiftLeft_eq', RjLLVM.Gen.Target.toNat_and31']

theorem eval_bin32 (ρ : VEnv) (o : VBin) {a : VExpr} (b : VExpr) (ha : a.width = 32) :
    (bin o a b).eval ρ = (o.f (BitVec.ofNat 32 (a.eval ρ)) (BitVec.ofNat 32 (b.eval ρ))).toNat := by
  have key : ∀ w (_ : w = 32) (x y : Nat),
      (o.f (BitVec.ofNat w x) (BitVec.ofNat w y)).toNat =
        (o.f (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)).toNat := by
    intro w h x y; subst h; rfl
  exact key a.width ha _ _

theorem eval_shl32 (ρ : VEnv) {a : VExpr} (k : Nat) (ha : a.width = 32) :
    (shl a k).eval ρ = (BitVec.ofNat 32 (a.eval ρ) <<< k).toNat := by
  have key : ∀ w (_ : w = 32) (x : Nat),
      (BitVec.ofNat w x <<< k).toNat = (BitVec.ofNat 32 x <<< k).toNat := by
    intro w h x; subst h; rfl
  exact key a.width ha _

theorem ofNat_toNat32 (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by simp

/-- **A two-source operation of the elementwise subset is its `VExpr`.** -/
theorem binE_eval (ρ : VEnv) {op : BOp} {a : SrcK} {ea ec e : VExpr} {va vc : BitVec 32}
    (h : binE op a ea ec = some e) (hw : ec.width = 32) (hwa : ea.width = 32)
    (hva : va = BitVec.ofNat 32 (ea.eval ρ)) (hvc : vc = BitVec.ofNat 32 (ec.eval ρ))
    (hconst : ∀ v, a = .const v → va = v) :
    op.F va vc = BitVec.ofNat 32 (e.eval ρ) := by
  cases op <;> simp only [binE, Option.some.injEq, reduceCtorEq] at h
  case lshlrev =>
    cases a <;> simp only [Option.some.injEq, reduceCtorEq] at h
    case const v =>
      subst h
      rw [hconst v rfl, hvc, eval_shl32 ρ _ hw, ofNat_toNat32]
      simp only [BOp.F, lane_lshlrev_b32_eq, shl_eq_mod]
  all_goals
    subst h
    rw [eval_bin32 ρ _ _ hwa, ofNat_toNat32, hva, hvc]
    first
    | (simp only [BOp.F, addNc_eq]; rfl)
    | rfl

/-- **A VOPD slot of the elementwise subset is its `VExpr`.** -/
theorem dualE_eval (ρ : VEnv) {op : DOp} {a : SrcK} {ea ec e : VExpr} {va vc : BitVec 32}
    (h : dualE op a ea ec = some e) (hw : ec.width = 32) (hwa : ea.width = 32)
    (hva : va = BitVec.ofNat 32 (ea.eval ρ)) (hvc : vc = BitVec.ofNat 32 (ec.eval ρ))
    (hconst : ∀ v, a = .const v → va = v) :
    op.F va vc = BitVec.ofNat 32 (e.eval ρ) := by
  cases op <;> simp only [dualE, Option.some.injEq, reduceCtorEq] at h
  case mov => subst h; exact hva
  case lshlrev => exact binE_eval (op := .lshlrev) ρ h hw hwa hva hvc hconst
  case add => exact binE_eval (op := .add) ρ h hw hwa hva hvc hconst

theorem width_binE {op : BOp} {a : SrcK} {ea ec e : VExpr} (h : binE op a ea ec = some e)
    (hw : ec.width = 32) (hwa : ea.width = 32) : e.width = 32 := by
  cases op <;> simp only [binE, Option.some.injEq, reduceCtorEq] at h
  case lshlrev =>
    cases a <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; exact hw
  all_goals (subst h; exact hwa)

/-! ## Stored bytes -/

theorem div_mod_concat {hi lo j : Nat} (hlo : lo < 2 ^ 32) :
    (hi * 2 ^ 32 + lo) / 2 ^ (8 * j) % 2 ^ 8 =
      if j < 4 then lo / 2 ^ (8 * j) % 2 ^ 8 else hi / 2 ^ (8 * (j - 4)) % 2 ^ 8 := by
  split
  · rename_i hj
    have e : hi * 2 ^ 32 = (hi * 2 ^ (32 - 8 * j - 8) * 2 ^ 8) * 2 ^ (8 * j) := by
      rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      congr 2; omega
    rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
  · rename_i hj
    have e : 2 ^ (8 * j) = 2 ^ 32 * 2 ^ (8 * (j - 4)) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Byte `j` of a value whose low 32 bits are `lo`. -/
theorem byte_concat32 (ρ : VEnv) (hi lo : VExpr) (hlo : lo.width = 32) (j : Nat) :
    ((concat hi lo).byte j).eval ρ =
      if j < 4 then (lo.byte j).eval ρ else (hi.byte (j - 4)).eval ρ := by
  have hl := hlo ▸ eval_lt ρ lo
  simp only [byte, eval, hlo]
  rw [div_mod_concat hl]

/-- Byte `j` of the little-endian concatenation of 32-bit values `xs`: byte `j % 4` of element
`j / 4`. -/
theorem byte_ofElems (ρ : VEnv) :
    ∀ (xs : List VExpr), xs ≠ [] → (∀ y ∈ xs, y.width = 32) → ∀ j, j < 4 * xs.length →
      ((ofElems xs).byte j).eval ρ = (xs.getD (j / 4) (const 0 0)).eval ρ / 2 ^ (8 * (j % 4)) % 2 ^ 8
  | [], h, _, _, _ => absurd rfl h
  | [x], _, _, j, hj => by
    simp only [List.length_singleton] at hj
    simp only [ofElems, byte, eval, show j / 4 = 0 by omega, show j % 4 = j by omega,
      List.getD_cons_zero]
  | x :: y :: ys, _, hw, j, hj => by
    have hx := hw x (by simp)
    show ((concat (ofElems (y :: ys)) x).byte j).eval ρ = _
    rw [byte_concat32 ρ _ _ hx]
    split
    · rename_i hj4
      simp only [byte, eval, show j / 4 = 0 by omega, show j % 4 = j by omega, List.getD_cons_zero]
    · rename_i hj4
      rw [byte_ofElems ρ (y :: ys) (by simp) (fun z hz => hw z (List.mem_cons_of_mem _ hz)) (j - 4)
        (by simp only [List.length_cons] at hj ⊢; omega)]
      rw [show j / 4 = (j - 4) / 4 + 1 by omega, show j % 4 = (j - 4) % 4 by omega]
      simp only [List.getD_cons_succ]

/-- **Byte `j` of a stored value** is byte `j % 4` of VGPR `R + j / 4`. -/
theorem storeVal_byte (ρ : VEnv) {A : VAState} {R sz : Nat} {e : VExpr}
    (h : storeVal A R sz = some e) (hw : ∀ r x, A.vg r = some x → x.width = 32) {j : Nat}
    (hj : j < sz) : ∃ x, A.vg (R + j / 4) = some x ∧
      (e.byte j).eval ρ = x.eval ρ / 2 ^ (8 * (j % 4)) % 2 ^ 8 := by
  unfold storeVal at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    refine ⟨x, by rw [show j / 4 = 0 by omega, Nat.add_zero]; exact hx, ?_⟩
    simp only [byte, eval, Nat.pow_zero, Nat.div_one, show j % 4 = j by omega]
    generalize x.eval ρ = v
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
  · exact ⟨e, by rw [show j / 4 = 0 by omega, Nat.add_zero]; exact h,
      by simp only [show j % 4 = j by omega]; rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
    have hws : ∀ u ∈ [x, y, z], u.width = 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro u hu
      rcases hu with h | h | h
      · exact h ▸ hw _ _ hx
      · exact h ▸ hw _ _ hy
      · exact h ▸ hw _ _ hz
    rw [byte_ofElems ρ _ (by simp) hws j (by simp; omega)]
    rcases (by omega : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2) with hq | hq | hq <;> rw [hq]
    · exact ⟨x, by simpa using hx, rfl⟩
    · exact ⟨y, by simpa using hy, rfl⟩
    · exact ⟨z, by simpa using hz, rfl⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, z, hz, u, hu, rfl⟩ := h
    have hws : ∀ v ∈ [x, y, z, u], v.width = 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro v hv
      rcases hv with h | h | h | h
      · exact h ▸ hw _ _ hx
      · exact h ▸ hw _ _ hy
      · exact h ▸ hw _ _ hz
      · exact h ▸ hw _ _ hu
    rw [byte_ofElems ρ _ (by simp) hws j (by simp; omega)]
    rcases (by omega : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3) with hq | hq | hq | hq <;>
      rw [hq]
    · exact ⟨x, by simpa using hx, rfl⟩
    · exact ⟨y, by simpa using hy, rfl⟩
    · exact ⟨z, by simpa using hz, rfl⟩
    · exact ⟨u, by simpa using hu, rfl⟩
  · cases h

end RjLLVM.Gen.Vec.Target
