import RjLLVM.Gen.Vec.Expr
import RjLLVM.LLVM.Fill

/-!
# `uitofp` to `float` of a narrow integer is `f32OfNat`

lean-nano-llvm evaluates `uitofp` (`evalConversionExec` → `evalConversionNoMem`, an elementwise
`mapListOracle` for vectors) by `evalIntToFP`, which rounds the unsigned value with
`IEEEFloat.ofUnsignedBitVec` (`roundExact … n 1 0`), stores it unchanged (`fromSemantic` is the
identity except for `ppc_fp128`) and applies the input fast-math flags (`fmfIn`; none here, so no
oracle draw).

* `ofUnsignedBitVec_f32`: for `x : BitVec w`, `w ≤ 24`, under every rounding mode, the result is
  the binary32 value with bits `f32OfNat x.toNat` (`RjLLVM.Gen.Vec.f32OfNat`): the value has at
  most 24 significant bits, so the rounding is exact.
* `uitofp_scalar`: the scalar `evalIntToFP` result, oracle unchanged, in every configuration.
* `uitofp_vec_le24`, `uitofp_vec`: the vector `uitofp <n x iw>` (`w ≤ 24`; `w = 8` in the launch
  environment `laneCfg l`) gives the lanes `.float .float (.value ⟨BitVec.ofNat 32 (f32OfNat _)⟩)`;
  memory and oracle unchanged.

`roundExact` uses the private `floorLog2Rat` and `shouldRoundUp`; `privIEEE%` names them (the
proof only reduces them by definitional unfolding).
-/

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics RjLLVM.LLVM
open RjLLVM.LLVM.Fill (laneCfg)

-- `privIEEE% f`: the private constant `LeanNanoLlvm.IEEEFloat.f` of `LeanNanoLlvm/Util/IEEEFloat.lean`.
open Lean Elab Term in
local elab "privIEEE% " id:ident : term => do
  let n := (Name.mkNum `_private.LeanNanoLlvm.Util.IEEEFloat 0) ++ (`LeanNanoLlvm.IEEEFloat ++ id.getId)
  unless (← getEnv).contains n do throwError "no constant {n}"
  return mkConst n

theorem topBit_eq_log2 : ∀ (k v : Nat), v ≠ 0 → v < 2 ^ k → topBit k v = Nat.log2 v
  | 0, v, h0, h => by simp at h; omega
  | k + 1, v, h0, h => by
    unfold topBit
    split
    · next hk =>
      have h1 := (Nat.log2_lt (n := v) (k := k + 1) h0).2 h
      have h2 : ¬ Nat.log2 v < k := fun h' => by have := (Nat.log2_lt h0).1 h'; omega
      omega
    · next hk => exact topBit_eq_log2 k v h0 (by omega)

theorem floorLog2Rat_one (n : Nat) (h : n ≠ 0) :
    (privIEEE% floorLog2Rat) n 1 = (Nat.log2 n : Int) := by
  show (let d : Int := (Nat.log2 n : Int) - (Nat.log2 1 : Int)
        if d ≥ 0 then (if n < 1 <<< d.toNat then d - 1 else d)
        else (if n <<< (-d).toNat < 1 then d - 1 else d)) = _
  have hl : Nat.log2 1 = 0 := by decide
  have := Nat.log2_self_le h
  simp only [hl, Nat.one_shiftLeft]
  split
  · split
    · next h1 => simp at h1; omega
    · omega
  · omega

theorem roundExact_single (rm : RoundingMode) (n : Nat) (h0 : n ≠ 0) (h : n < 2 ^ 24) :
    IEEEFloat.roundExact .single rm false n 1 0 =
      IEEEFloat.pack .single false (127 + Nat.log2 n) (n * 2 ^ (23 - Nat.log2 n) - 2 ^ 23) := by
  have he : Nat.log2 n < 24 := (Nat.log2_lt h0).2 h
  have h1 := Nat.log2_self_le h0
  have h2 := Nat.lt_log2_self (n := n)
  have hsr : ∀ q, (privIEEE% shouldRoundUp) rm false q 0 1 = false := fun _ => rfl
  unfold IEEEFloat.roundExact
  rw [floorLog2Rat_one n h0]
  generalize hE : Nat.log2 n = E at *
  have hA : ¬ (128 : Int) < E := by omega
  have hB : ¬ (E : Int) < -151 := by omega
  have hC : ¬ (E : Int) < -126 := by omega
  have hD : (E : Int) - 23 ≤ 0 := by omega
  have hT : (-((E : Int) - 23)).toNat = 23 - E := by omega
  have hq : n * 2 ^ (23 - E) < 16777216 := by
    have : 2 ^ (E + 1) * 2 ^ (23 - E) = 16777216 := by
      rw [← Nat.pow_add]; rw [show E + 1 + (23 - E) = 24 by omega]
    rw [← this]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  have hF : ¬ (127 : Int) < E := by omega
  have hG : ((E : Int) + 127).toNat = 127 + E := by omega
  simp [FloatFormat.single, h0, hA, hB, hC, hD, hT]
  simp only [Nat.shiftLeft_eq, Nat.mod_one, hsr]
  simp only [Bool.false_eq_true, ite_false, Nat.not_le.2 hq, hF, hG]

theorem pack_single (E S : Nat) (hE : E < 256) (hS : S < 2 ^ 23) :
    IEEEFloat.pack .single false E S = ⟨BitVec.ofNat 32 (E * 2 ^ 23 + S)⟩ := by
  have h1 : E &&& 255 = E := by
    rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hE
  have h2 : S &&& (1 <<< 23 - 1) = S := by
    rw [show (1 <<< 23 - 1 : Nat) = 2 ^ 23 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hS
  unfold IEEEFloat.pack
  simp only [FloatFormat.single, FloatFormat.fieldBits, FloatFormat.expMask, FloatFormat.sigMask,
    Bool.false_eq_true, ite_false, Bool.false_and, Nat.zero_or, Nat.or_zero]
  rw [show (1 <<< 8 - 1 : Nat) = 255 by rfl, h1, h2, Nat.shiftLeft_eq, Nat.mul_comm E,
    Nat.two_pow_add_eq_or_of_lt hS]
  rfl

theorem f32OfNat_eq (n : Nat) (h0 : n ≠ 0) (h : n < 2 ^ 24) :
    f32OfNat n = (127 + Nat.log2 n) * 2 ^ 23 + (n * 2 ^ (23 - Nat.log2 n) - 2 ^ 23) := by
  have he : Nat.log2 n < 24 := (Nat.log2_lt h0).2 h
  have h1 := Nat.log2_self_le h0
  have h2 := Nat.lt_log2_self (n := n)
  unfold f32OfNat
  simp only [h0, ↓reduceIte]
  rw [topBit_eq_log2 24 n h0 h]
  generalize Nat.log2 n = E at *
  have hlo : 2 ^ 23 ≤ n * 2 ^ (23 - E) := by
    have : 2 ^ E * 2 ^ (23 - E) = 2 ^ 23 := by rw [← Nat.pow_add, show E + (23 - E) = 23 by omega]
    rw [← this]; exact Nat.mul_le_mul_right _ h1
  have hhi : n * 2 ^ (23 - E) < 2 ^ 24 := by
    have : 2 ^ (E + 1) * 2 ^ (23 - E) = 2 ^ 24 := by
      rw [← Nat.pow_add, show E + 1 + (23 - E) = 24 by omega]
    rw [← this]; exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
  show (127 + E) * 2 ^ 23 + n * 2 ^ (23 - E) % 2 ^ 23 = _
  rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt (by omega)]

/-- **`uitofp` to `float` of an integer of at most 24 bits is exact**: under every rounding mode,
the result is the binary32 value whose bits are `f32OfNat x.toNat`. -/
theorem ofUnsignedBitVec_f32 (rm : RoundingMode) {w : Nat} (x : BitVec w) (hw : w ≤ 24) :
    IEEEFloat.ofUnsignedBitVec FloatFormat.single rm x = ⟨BitVec.ofNat 32 (f32OfNat x.toNat)⟩ := by
  have hx : x.toNat < 2 ^ 24 :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hw)
  unfold IEEEFloat.ofUnsignedBitVec
  by_cases h0 : x.toNat = 0
  · simp only [h0]; rfl
  · have he : Nat.log2 x.toNat < 24 := (Nat.log2_lt h0).2 hx
    simp only [beq_iff_eq, h0, ite_false]
    rw [roundExact_single rm _ h0 hx, f32OfNat_eq _ h0 hx]
    apply pack_single _ _ (by omega)
    have h1 := Nat.lt_log2_self (n := x.toNat)
    have : x.toNat * 2 ^ (23 - Nat.log2 x.toNat) < 2 ^ 24 := by
      have : 2 ^ (Nat.log2 x.toNat + 1) * 2 ^ (23 - Nat.log2 x.toNat) = 2 ^ 24 := by
        rw [← Nat.pow_add, show Nat.log2 x.toNat + 1 + (23 - Nat.log2 x.toNat) = 24 by omega]
      rw [← this]; exact Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
    omega

/-- **Scalar `uitofp … to float`** (no `nneg`, no fast-math flags) of an integer of at most 24
bits, in every configuration (so in `laneCfg l`): the binary32 value with bits `f32OfNat x.toNat`;
no oracle draw. -/
theorem uitofp_scalar (cfg : SemanticsConfig) {w : Nat} (x : BitVec w) (hw : w ≤ 24)
    (o : OracleState) :
    evalIntToFP .float cfg false false {} (.value x) o =
      (.value ⟨BitVec.ofNat 32 (f32OfNat x.toNat)⟩, o) := by
  show fmfIn {} (IEEEFloat.ofUnsignedBitVec FloatFormat.single cfg.roundingMode x) o = _
  rw [ofUnsignedBitVec_f32 _ x hw]
  rfl

theorem mapListOracle_map {α : Type} (f : RegisterValue → OracleState →
      Except ExecError (RegisterValue × OracleState)) (g h : α → RegisterValue)
    (hf : ∀ x o, f (g x) o = .ok (h x, o)) (xs : List α) (o : OracleState) :
    mapListOracle f (xs.map g) o = .ok (xs.map h, o) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, mapListOracle, hf]
    simp only [bind, Except.bind, ih]
    rfl

/-- **Vector `uitofp <n x iw> … to <n x float>`**, `w ≤ 24`, in every configuration: lane `i` is
the binary32 value with bits `f32OfNat xs[i].toNat`; memory and oracle unchanged. (The lengths in
the types are not read.) -/
theorem uitofp_vec_le24 (dl : DataLayout) (cfg : SemanticsConfig) (mem : MemoryState) {w : Nat}
    (hw : w ≤ 24) (n : Nat) (xs : List (BitVec w)) (o : OracleState) :
    evalConversionExec dl cfg mem (.uitofp false {}) (.vector n (.int w))
        (.vector (.int w) (xs.map fun x => .bv w (.value x))) (.vector n (.float .float)) o =
      .ok (.vector (.float .float)
        (xs.map fun x => .float .float (.value ⟨BitVec.ofNat 32 (f32OfNat x.toNat)⟩)), mem, o) := by
  unfold evalConversionExec evalConversionNoMem
  simp only [LlvmType.scalarType]
  rw [mapListOracle_map _ (fun x : BitVec w => .bv w (.value x))
    (fun x => .float .float (.value ⟨BitVec.ofNat 32 (f32OfNat x.toNat)⟩))]
  intro x o
  simp only [uitofp_scalar cfg x hw o]

/-- **Vector `uitofp <n x i8> … to <n x float>`** in the launch environment of work-item `l`. -/
theorem uitofp_vec (dl : DataLayout) (l : Nat) (mem : MemoryState) (xs : List (BitVec 8))
    (o : OracleState) :
    evalConversionExec dl (laneCfg l) mem (.uitofp false {}) (.vector xs.length (.int 8))
        (.vector (.int 8) (xs.map fun x => .bv 8 (.value x))) (.vector xs.length (.float .float)) o =
      .ok (.vector (.float .float)
        (xs.map fun x => .float .float (.value ⟨BitVec.ofNat 32 (f32OfNat x.toNat)⟩)), mem, o) :=
  uitofp_vec_le24 dl (laneCfg l) mem (by decide) xs.length xs o

end RjLLVM.Gen.Vec.Source
