-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Source.Analyze
import RjLLVM.LLVM.Load
import RjLLVM.LLVM.Fill

/-!
# Bytes of vector values

The byte form of the vector values of the class, in a little-endian data layout:

* `getLogicalBit_setLogicalBit`, `getLogicalBit_writeBitLoop`: the bits after a write;
* `valueToBytes_vec`: the bytes a `store` of a vector of defined integers or floats writes are
  the bytes of the concatenation of the element bits (`vecBit`), one `ofBits` byte each;
* `bytesToValue_vec`: a `load` of `<n x iw>` from bytes that are all `ofBits` gives the elements
  the bits spell, with no `undef` bit.
-/

set_option linter.unusedSimpArgs false

namespace RjLLVM.Gen.Vec.Source

open LeanNanoLlvm LeanNanoLlvm.AST LeanNanoLlvm.Semantics
open RjLLVM.LLVM.Fill (ofBits)

/-! ## Bits of a byte -/

theorem getBit_setBit (b : MemByte) {i j : Nat} (v : MemBit) (hi : i < 8) (hj : j < 8) :
    (b.setBit j v).getBit i = if i = j then v else b.getBit i := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem getBit_ofBits (b : BitVec 8) {i : Nat} (hi : i < 8) :
    (ofBits b).getBit i = .concrete (b.getLsbD i) none := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Two bytes with the same eight bits are equal. -/
theorem memByte_ext {a b : MemByte} (h : ∀ i, i < 8 → a.getBit i = b.getBit i) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := b
  have e0 := h 0 (by omega); have e1 := h 1 (by omega); have e2 := h 2 (by omega)
  have e3 := h 3 (by omega); have e4 := h 4 (by omega); have e5 := h 5 (by omega)
  have e6 := h 6 (by omega); have e7 := h 7 (by omega)
  simp only [MemByte.getBit] at e0 e1 e2 e3 e4 e5 e6 e7
  subst e0 e1 e2 e3 e4 e5 e6 e7; rfl

/-! ## Logical bits in a little-endian layout -/

variable {dl : DataLayout}

theorem getLogicalBit_le (hle : dl.isLittleEndian = true) (bs : Array MemByte) (i : Nat) :
    getLogicalBit dl bs i = (bs.getD (i / 8) MemByte.poison).getBit (i % 8) := by
  unfold getLogicalBit getLogicalByte
  rw [if_pos hle]

theorem updateList_get (bo : Nat) (v : MemBit) :
    ∀ (k : Nat) (data : List MemByte) (i : Nat),
      (setLogicalBit.updateList v bo k data)[i]? = if i = k then data[i]?.map (·.setBit bo v)
        else data[i]?
  | k, [], i => by cases k <;> simp [setLogicalBit.updateList]
  | 0, b :: rest, i => by
    cases i <;> simp [setLogicalBit.updateList]
  | k + 1, b :: rest, i => by
    cases i with
    | zero => simp [setLogicalBit.updateList]
    | succ i =>
      simp only [setLogicalBit.updateList, List.getElem?_cons_succ]
      rw [updateList_get bo v k rest i]
      simp

theorem updateList_length (bo : Nat) (v : MemBit) :
    ∀ (k : Nat) (data : List MemByte), (setLogicalBit.updateList v bo k data).length = data.length
  | k, [] => by cases k <;> rfl
  | 0, b :: rest => rfl
  | k + 1, b :: rest => by
    simp only [setLogicalBit.updateList, List.length_cons, updateList_length bo v k rest]

theorem setLogicalBit_size (hle : dl.isLittleEndian = true) (bs : Array MemByte) (j : Nat)
    (v : MemBit) : (setLogicalBit dl bs j v).size = bs.size := by
  obtain ⟨data⟩ := bs
  unfold setLogicalBit
  simp only [hle, ↓reduceIte, List.size_toArray]
  exact updateList_length _ _ _ _

theorem setLogicalBit_get? (hle : dl.isLittleEndian = true) (bs : Array MemByte) (j : Nat)
    (v : MemBit) (k : Nat) :
    (setLogicalBit dl bs j v)[k]? =
      if k = j / 8 then bs[k]?.map (·.setBit (j % 8) v) else bs[k]? := by
  obtain ⟨data⟩ := bs
  unfold setLogicalBit
  simp only [hle, ↓reduceIte, List.getElem?_toArray]
  exact updateList_get _ v _ data k

/-- **One bit written.** -/
theorem getLogicalBit_setLogicalBit (hle : dl.isLittleEndian = true) (bs : Array MemByte)
    (j : Nat) (v : MemBit) (i : Nat) :
    getLogicalBit dl (setLogicalBit dl bs j v) i =
      if i = j ∧ j / 8 < bs.size then v else getLogicalBit dl bs i := by
  rw [getLogicalBit_le hle, getLogicalBit_le hle, Array.getD_eq_getD_getElem?,
    Array.getD_eq_getD_getElem?, setLogicalBit_get? hle]
  by_cases hk : i / 8 = j / 8
  · rw [if_pos hk]
    cases hb : bs[i / 8]? with
    | none =>
      have : ¬ (j / 8 < bs.size) := by rw [Array.getElem?_eq_none_iff] at hb; omega
      simp [this]
    | some b =>
      have hs : j / 8 < bs.size := by have := (Array.getElem?_eq_some_iff.1 hb).1; omega
      simp only [Option.map_some, Option.getD_some]
      rw [getBit_setBit _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
      by_cases hij : i = j
      · subst hij; simp [hs]
      · have : i % 8 ≠ j % 8 := fun h => hij (by omega)
        simp [this, hij]
  · rw [if_neg hk, if_neg (fun h => hk (by rw [h.1]))]

/-- **A run of bits written** (`writeBitLoop`): bit `off + i + t`, `t < rem`, is `f (i + t)`, if
its byte is in the array. -/
theorem getLogicalBit_writeBitLoop (hle : dl.isLittleEndian = true) (off : Nat) (f : Nat → MemBit) :
    ∀ (rem i : Nat) (bs : Array MemByte) (b : Nat),
      (writeBitLoop dl off f i rem bs).size = bs.size ∧
      getLogicalBit dl (writeBitLoop dl off f i rem bs) b =
        if off + i ≤ b ∧ b < off + i + rem ∧ b / 8 < bs.size then f (b - off)
        else getLogicalBit dl bs b
  | 0, i, bs, b => by simp [writeBitLoop]; intros; omega
  | rem + 1, i, bs, b => by
    simp only [writeBitLoop]
    generalize hs : setLogicalBit dl bs (off + i) (f i) = s
    obtain ⟨data⟩ := s
    have ih := getLogicalBit_writeBitLoop hle off f rem (i + 1) ⟨data⟩ b
    have hsz := setLogicalBit_size hle bs (off + i) (f i)
    rw [hs] at hsz
    have hb := getLogicalBit_setLogicalBit hle bs (off + i) (f i) b
    rw [hs] at hb
    refine ⟨ih.1.trans hsz, ?_⟩
    rw [ih.2, hb, hsz]
    by_cases h1 : off + (i + 1) ≤ b ∧ b < off + (i + 1) + rem ∧ b / 8 < bs.size
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      by_cases h2 : b = off + i
      · subst h2
        by_cases h3 : (off + i) / 8 < bs.size
        · simp [h3]
        · simp [h3]
      · rw [if_neg (by omega)]
        rw [if_neg (by omega)]

/-! ## The bits of a vector value -/

/-- Bit `b` of the concatenation of elements of `eb` bits (element 0 lowest), each given as a
natural number. -/
def vecBit (eb : Nat) (xs : List Nat) (b : Nat) : Bool :=
  (xs.getD (b / eb) 0).testBit (b % eb)

/-- The defined value of an element: an integer of `e.bits` bits or the binary32 float with
these bits. -/
def VElem.val : VElem → Nat → RegisterValue
  | .int w, v => .bv w (.value (BitVec.ofNat w v))
  | .f32, v => .float .float (.value ⟨BitVec.ofNat 32 v⟩)

/-- The bits a scalar store of an element writes. -/
theorem writeScalarBits_elem (hle : dl.isLittleEndian = true) (e : VElem) (v : Nat)
    (hsz : dl.typeSizeInBits e.ty = e.bits) (off : Nat) (bs : Array MemByte) :
    writeScalarBits dl (e.val v) e.ty off false bs =
      writeBitLoop dl off (fun i => .concrete ((v % 2 ^ e.bits).testBit i) none) 0 e.bits bs := by
  cases e with
  | int w =>
    simp only [VElem.val, VElem.ty, VElem.bits] at hsz ⊢
    unfold writeScalarBits
    simp only [hsz, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
    congr 1
    funext i
    rcases Nat.lt_or_ge i w with h | h
    · simp only [h, ↓reduceIte]
      rw [BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
    · simp [show ¬ i < w by omega, Nat.testBit_mod_two_pow, show ¬ i < w by omega]
  | f32 =>
    simp only [VElem.val, VElem.ty, VElem.bits] at hsz ⊢
    unfold writeScalarBits
    simp only [hsz, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, floatStorageBits]
    congr 1
    funext i
    rcases Nat.lt_or_ge i 32 with h | h
    · simp [h, BitVec.toNat_ofNat]; rfl
    · simp only [show ¬ i < 32 by omega, ↓reduceIte]
      simp only [Nat.testBit_mod_two_pow]
      simp [show ¬ i < 32 by omega]

theorem writeBitLoop_size (hle : dl.isLittleEndian = true) (off : Nat) (f : Nat → MemBit)
    (rem i : Nat) (bs : Array MemByte) : (writeBitLoop dl off f i rem bs).size = bs.size :=
  (getLogicalBit_writeBitLoop hle off f rem i bs 0).1

theorem writeScalarBits_size (hle : dl.isLittleEndian = true) (val : RegisterValue) (ty : LlvmType)
    (off : Nat) (wp : Bool) (bs : Array MemByte) :
    (writeScalarBits dl val ty off wp bs).size = bs.size := by
  unfold writeScalarBits
  split <;> (try split) <;> first | rfl | exact writeBitLoop_size hle _ _ _ _ _

/-- The element writes of a vector store, from element `idx` on. -/
theorem writeElems_spec (hle : dl.isLittleEndian = true) (e : VElem)
    (hsz : dl.typeSizeInBits e.ty = e.bits) (hpos : 0 < e.bits) (n : Nat) (xs : List Nat) :
    ∀ (rem idx : Nat) (arr : Array MemByte) (b : Nat),
      (valueToBytes.writeElems dl e.ty e.bits (n * e.bits) (xs.map e.val) idx rem arr).size =
        arr.size ∧
      (idx + rem ≤ xs.length →
      getLogicalBit dl (valueToBytes.writeElems dl e.ty e.bits (n * e.bits) (xs.map e.val) idx rem arr)
          b =
        if idx * e.bits ≤ b ∧ b < (idx + rem) * e.bits ∧ b / 8 < arr.size then
          .concrete (vecBit e.bits xs b) none
        else getLogicalBit dl arr b)
  | 0, idx, arr, b => by simp [valueToBytes.writeElems]; intros; omega
  | rem + 1, idx, arr, b => by
    simp only [valueToBytes.writeElems, hle, ↓reduceIte]
    rcases Nat.lt_or_ge idx xs.length with hidx | hidx
    · have hget : (xs.map e.val).getD idx (RegisterValue.poisonOf e.ty) = e.val (xs[idx]'hidx) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
      rw [hget, writeScalarBits_elem hle e _ hsz]
      have hw := getLogicalBit_writeBitLoop hle (idx * e.bits)
        (fun i => .concrete ((xs[idx] % 2 ^ e.bits).testBit i) none) e.bits 0 arr b
      have ih := writeElems_spec hle e hsz hpos n xs rem (idx + 1)
        (writeBitLoop dl (idx * e.bits) (fun i => .concrete ((xs[idx] % 2 ^ e.bits).testBit i) none)
          0 e.bits arr) b
      rw [hw.1] at ih
      refine ⟨ih.1, fun hlen => ?_⟩
      rw [ih.2 (by omega), hw.2]
      have e1 : (idx + 1) * e.bits = idx * e.bits + e.bits := Nat.succ_mul _ _
      have e2 : (idx + 1 + rem) * e.bits = idx * e.bits + e.bits + rem * e.bits := by
        rw [Nat.add_mul, e1]
      have e3 : (idx + (rem + 1)) * e.bits = idx * e.bits + e.bits + rem * e.bits := by
        rw [← e2, show idx + (rem + 1) = idx + 1 + rem by omega]
      rw [e2, e3, e1]
      by_cases h1 : idx * e.bits + e.bits ≤ b ∧ b < idx * e.bits + e.bits + rem * e.bits ∧
          b / 8 < arr.size
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1]
        by_cases h2 : idx * e.bits ≤ b ∧ b < idx * e.bits + e.bits ∧ b / 8 < arr.size
        · rw [if_pos (by omega), if_pos (by omega)]
          have hq : b / e.bits = idx := by
            apply Nat.div_eq_of_lt_le
            · exact h2.1
            · rw [e1]; exact h2.2.1
          have hr : b - idx * e.bits = b % e.bits := by
            have := Nat.div_add_mod b e.bits
            rw [hq, Nat.mul_comm] at this; omega
          simp only [vecBit, hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
            Option.getD_some, hr, Nat.testBit_mod_two_pow, Nat.mod_lt _ hpos, decide_true,
            Bool.true_and]
        · rw [if_neg (by omega), if_neg (by omega)]
    · have ih := writeElems_spec hle e hsz hpos n xs rem (idx + 1)
        (writeScalarBits dl ((xs.map e.val).getD idx (RegisterValue.poisonOf e.ty)) e.ty
          (idx * e.bits) false arr) b
      exact ⟨ih.1.trans (writeScalarBits_size hle _ _ _ _ _), fun hlen => absurd hlen (by omega)⟩

/-- **The bytes of a vector store**: byte `j` holds bits `8 j` to `8 j + 7` of any number `V`
whose bits are the element bits. -/
theorem valueToBytes_vec (hle : dl.isLittleEndian = true) (cfg : SemanticsConfig) (e : VElem)
    (hsz : dl.typeSizeInBits e.ty = e.bits) (hpos : 0 < e.bits) (h8 : e.bits % 8 = 0)
    (xs : List Nat) (n : Nat) (hn : xs.length = n)
    (hst : dl.typeStoreSize (.vector n e.ty) = n * (e.bits / 8)) (V : Nat)
    (hV : ∀ b, b < n * e.bits → vecBit e.bits xs b = V.testBit b) :
    valueToBytes dl cfg (.vector e.ty (xs.map e.val)) (.vector n e.ty) =
      Array.ofFn (n := n * (e.bits / 8)) fun j => ofBits (BitVec.ofNat 8 (V / 2 ^ (8 * j.val))) := by
  have hrem : n * e.bits % 8 = 0 := by rw [Nat.mul_mod, h8]; simp
  have hbits : e.bits = 8 * (e.bits / 8) := by omega
  simp only [valueToBytes, hst, hsz, hrem, beq_self_eq_true, Bool.true_or, ↓reduceIte]
  have hw := writeElems_spec hle e hsz hpos n xs n 0
    (Array.replicate (n * (e.bits / 8)) MemByte.zero)
  apply Array.ext
  · rw [(hw 0).1]; simp
  · intro j h1 h2
    have hj : j < n * (e.bits / 8) := by simpa using h2
    have hjb : 8 * j + 7 < n * e.bits := by
      have : n * e.bits = 8 * (n * (e.bits / 8)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 8 n, Nat.mul_assoc, ← hbits]
      omega
    simp only [Array.getElem_ofFn]
    apply memByte_ext
    intro i hi
    have h := (hw (8 * j + i)).2 (by omega)
    rw [getLogicalBit_le hle, show (8 * j + i) / 8 = j by omega,
      show (8 * j + i) % 8 = i by omega, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem h1, Option.getD_some] at h
    rw [h, if_pos (by simp; omega), getBit_ofBits _ hi, hV _ (by omega), BitVec.getLsbD_ofNat,
      Nat.testBit_div_two_pow]
    simp [hi, Nat.add_comm]

theorem readScalarBits_int (cfg : SemanticsConfig) (bytes : Array MemByte) (w : Nat)
    (hsz : dl.typeSizeInBits (.int w) = w) (off m : Nat) (o : OracleState)
    (hb : ∀ k, k < w → getLogicalBit dl bytes (off + k) = .concrete (m.testBit k) none) :
    ∃ o', readScalarBits dl cfg bytes (.int w) off false o =
      (.bv w (.value (BitVec.ofNat w m)), false, o') := by
  have hl : ∀ o', readScalarBits.loop dl cfg bytes off w 0 w 0 false false true none false o' =
      (m % 2 ^ w, false, false, w == 0, (if w = 0 then none else none), false, o') := by
    intro o'
    rw [RjLLVM.LLVM.readScalarBits.loop_concrete dl cfg bytes off w m w 0 0 false false true none false o'
      (fun k hk => by simpa using hb k hk) (by omega)]
    simp [Nat.mod_one]
  unfold readScalarBits
  simp only [hsz, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left, hl, Bool.false_or,
    Bool.and_false]
  have hmod : BitVec.ofNat w (m % 2 ^ w) = BitVec.ofNat w m := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hmod]
  exact ⟨_, rfl⟩

theorem readElems_spec (hle : dl.isLittleEndian = true) (cfg : SemanticsConfig) (w : Nat)
    (hsz : dl.typeSizeInBits (.int w) = w) (vecBits : Nat) (bytes : Array MemByte) (N : Nat)
    (m : Nat → Nat)
    (hb : ∀ i k, i < N → k < w → getLogicalBit dl bytes (i * w + k) = .concrete ((m i).testBit k) none) :
    ∀ (rem idx : Nat) (acc : List RegisterValue) (hasU : Bool) (o : OracleState), idx + rem ≤ N →
      ∃ o', bytesToValue.readElems dl cfg (.int w) w vecBits bytes idx rem acc hasU o =
        (acc.reverse ++ (List.range' idx rem).map (fun i => .bv w (.value (BitVec.ofNat w (m i)))),
          hasU, o')
  | 0, idx, acc, hasU, o, _ => ⟨o, by simp [bytesToValue.readElems]⟩
  | rem + 1, idx, acc, hasU, o, hN => by
    simp only [bytesToValue.readElems, hle, ↓reduceIte]
    obtain ⟨o1, h1⟩ := readScalarBits_int cfg bytes w hsz (idx * w) (m idx) o
      (fun k hk => hb idx k (by omega) hk)
    rw [h1]
    obtain ⟨o2, h2⟩ := readElems_spec hle cfg w hsz vecBits bytes N m hb rem (idx + 1)
      (.bv w (.value (BitVec.ofNat w (m idx))) :: acc) (hasU || false) o1 (by omega)
    refine ⟨o2, ?_⟩
    rw [Bool.or_false] at h2
    simp only [h2, Bool.or_false, List.reverse_cons, List.range'_succ, List.map_cons,
      List.append_assoc, List.singleton_append]

/-- **A load of `<n x iw>`** from bytes whose bits are those of the numbers `m i` (element `i`
at bit `i * w`): the elements `m i`, with no `undef` bit. -/
theorem bytesToValue_vec (hle : dl.isLittleEndian = true) (cfg : SemanticsConfig)
    (bytes : Array MemByte) (n w : Nat) (hsz : dl.typeSizeInBits (.int w) = w)
    (h8 : n * w % 8 = 0) (m : Nat → Nat)
    (hb : ∀ i k, i < n → k < w → getLogicalBit dl bytes (i * w + k) = .concrete ((m i).testBit k) none)
    (o : OracleState) :
    ∃ o', bytesToValue dl cfg bytes (.vector n (.int w)) o =
      (.vector (.int w) ((List.range n).map fun i => .bv w (.value (BitVec.ofNat w (m i)))),
        false, o') := by
  simp only [bytesToValue, hsz, h8, beq_self_eq_true, Bool.true_or, ↓reduceIte]
  obtain ⟨o', h⟩ := readElems_spec hle cfg w hsz (n * w) bytes n m hb n 0 [] false o (by omega)
  refine ⟨o', ?_⟩
  rw [h, List.range_eq_range']
  simp

end RjLLVM.Gen.Vec.Source
