-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Expr
import RjLLVM.Gen.Source.Access

/-!
# Byte footprints, stores and the observation of the vector class

The elementwise class has one access shape: word `lane` of a 128-byte buffer. The vector class
has a byte-granular footprint:

* `VAcc`: one access of every work-item `l`: the bytes `stride * l + off` to
  `stride * l + off + size - 1` of the buffer of pointer parameter `param`, a read or a write;
* `VBuf`: the layout of one buffer in the contract: its size in bytes and the alignment of its
  base;
* `footOk`: the Boolean check that every access is inside its buffer for the 32 work-items, and
  that the writes of different work-items cannot meet: every access to a written buffer stays
  inside the work-item's own window `[stride * l, stride * l + stride)` with one stride, and the
  writes of one work-item to one buffer do not overlap. `footOk_cross` and `footOk_same` are the
  two facts;
* `VStore`: a store of every work-item: the value `val` (a `VExpr` of `8 n` bits) at byte
  `stride * l + off` of buffer `param`; `VStore.acc` is its footprint;
* `outByte stores mem args k n`: byte `n` of buffer `k` after the kernel, if every work-item
  does its stores: the byte of the value of the store that covers it, in the environment of the
  work-item that writes it, else the launch byte `mem k n`.

`VJoinOk ps bv src tgt` is the property of a join: the stores of the source and of the target
give the same bytes in every buffer, for every input. A join check (Track A) proves it from a
Boolean comparison of normal forms.

A store without a lane index (the `<7 x float>` store to `%out` of
`t_cvt_f32_ubyte_load_v7i8_to_v7f32` in llvm/llvm-project#252830) has stride 0: every
work-item writes the same 28 bytes. `footOk` is false for it (the window of stride 0 is empty),
so the class never accepts it (`racy_rejected`).
-/

namespace RjLLVM.Gen.Vec

open RjLLVM.Gen.Source (AccKind Perm)

/-! ## Accesses and buffers -/

/-- One access of every work-item (module docstring). -/
structure VAcc where
  param : Nat
  kind : AccKind
  /-- The bytes between two work-items. -/
  stride : Nat
  /-- The first byte of work-item 0. -/
  off : Nat
  /-- The number of bytes. -/
  size : Nat
  deriving DecidableEq, Repr

/-- The layout of one buffer in the contract. -/
structure VBuf where
  /-- `size_bytes`. -/
  size : Nat
  /-- The alignment of the base (`align`). -/
  align : Nat
  deriving DecidableEq, Repr

/-- The buffer of the elementwise class: 128 bytes, 4-byte aligned. -/
def VBuf.ew : VBuf := ⟨128, 4⟩

namespace VAcc

/-- Byte `n` of buffer `a.param` is one of the bytes that work-item `l` accesses. -/
def Covers (a : VAcc) (l n : Nat) : Prop :=
  a.stride * l + a.off ≤ n ∧ n < a.stride * l + a.off + a.size

/-- The access stays inside the window of its work-item: `off + size ≤ stride`. -/
def windowed (a : VAcc) : Bool := decide (0 < a.stride) && decide (a.off + a.size ≤ a.stride)

/-- The access is inside its buffer for the 32 work-items. -/
def inBuf (bv : Nat → VBuf) (a : VAcc) : Bool :=
  decide (a.stride * 31 + a.off + a.size ≤ (bv a.param).size)

/-- The byte ranges at work-item 0 of two accesses do not overlap. -/
def apart (a b : VAcc) : Bool := decide (a.off + a.size ≤ b.off) || decide (b.off + b.size ≤ a.off)

end VAcc

/-- Some access of the list writes buffer `k`. -/
def written (accs : List VAcc) (k : Nat) : Bool := accs.any fun a => a.kind = .write && a.param = k

/-- **The footprint check** (module docstring):

* every access is to a pointer parameter, not empty, and inside its buffer for the 32 work-items;
* every access to a written buffer is windowed, with the stride of every other access to it;
* two different writes (by position in the list) to one buffer do not overlap. -/
def footOk (ps : List Param) (bv : Nat → VBuf) (accs : List VAcc) : Bool :=
  accs.all (fun a => isPtrAt ps a.param && decide (0 < a.size) && a.inBuf bv) &&
  accs.all (fun a => !written accs a.param || (a.windowed &&
    accs.all fun b => b.param != a.param || b.stride == a.stride)) &&
  (List.range accs.length).all fun i => (List.range accs.length).all fun j =>
    i == j || match accs[i]?, accs[j]? with
      | some a, some b => !(a.kind = .write && b.kind = .write && a.param = b.param) || a.apart b
      | _, _ => true

theorem div_of_window {s l off size n : Nat} (hw : off + size ≤ s)
    (h1 : s * l + off ≤ n) (h2 : n < s * l + off + size) : n / s = l := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.succ_mul, Nat.mul_comm]; omega

theorem footOk_parts {ps : List Param} {bv : Nat → VBuf} {accs : List VAcc}
    (h : footOk ps bv accs = true) :
    (∀ a ∈ accs, isPtrAt ps a.param = true ∧ 0 < a.size ∧ a.inBuf bv = true) ∧
    (∀ a ∈ accs, written accs a.param = true → a.windowed = true ∧
      ∀ b ∈ accs, b.param = a.param → b.stride = a.stride) ∧
    (∀ (i j : Nat) (a b : VAcc), i ≠ j → accs[i]? = some a → accs[j]? = some b → a.kind = .write →
      b.kind = .write → a.param = b.param → a.apart b = true) := by
  simp only [footOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun a ha => ?_, fun a ha hw => ?_, fun i j a b hij hi hj hka hkb hp => ?_⟩
  · have := h1 a ha
    exact ⟨this.1.1, this.1.2, this.2⟩
  · have := h2 a ha
    simp only [hw, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    refine ⟨this.1, fun b hb hpb => ?_⟩
    rcases this.2 b hb with h' | h'
    · exact absurd hpb h'
    · exact h'
  · have hi' : i < accs.length := (List.getElem?_eq_some_iff.mp hi).1
    have hj' : j < accs.length := (List.getElem?_eq_some_iff.mp hj).1
    have := h3 i (List.mem_range.2 hi') j (List.mem_range.2 hj')
    simp only [Bool.or_eq_true, beq_iff_eq, hij, false_or, hi, hj, hka, hkb, hp,
      decide_true, Bool.and_true, Bool.not_true, Bool.false_or] at this
    exact this

theorem written_of_mem {accs : List VAcc} {w : VAcc} (hw : w ∈ accs) (hk : w.kind = .write) :
    written accs w.param = true := by
  simp only [written, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨w, hw, hk, rfl⟩

/-- **Different work-items do not meet at a written byte**: if `w` writes buffer `k`, no access
of another work-item to `k` covers a byte that `w` covers. -/
theorem footOk_cross {ps : List Param} {bv : Nat → VBuf} {accs : List VAcc}
    (h : footOk ps bv accs = true) {w a : VAcc} (hw : w ∈ accs) (hk : w.kind = .write)
    (ha : a ∈ accs) (hp : a.param = w.param) {l l' n : Nat} (hl : l ≠ l')
    (h1 : w.Covers l n) (h2 : a.Covers l' n) : False := by
  obtain ⟨-, hwin, -⟩ := footOk_parts h
  have hww := written_of_mem hw hk
  obtain ⟨hw1, hs⟩ := hwin w hw hww
  obtain ⟨ha1, -⟩ := hwin a ha (hp ▸ hww)
  have hsa := hs a ha hp
  simp only [VAcc.windowed, Bool.and_eq_true, decide_eq_true_eq] at hw1 ha1
  have e1 := div_of_window hw1.2 h1.1 h1.2
  have e2 := div_of_window ha1.2 h2.1 h2.2
  rw [hsa] at e2
  exact hl (e1.symm.trans e2)

/-- **The writes of one work-item to one buffer do not overlap.** -/
theorem footOk_same {ps : List Param} {bv : Nat → VBuf} {accs : List VAcc}
    (h : footOk ps bv accs = true) {i j : Nat} {a b : VAcc} (hij : i ≠ j)
    (hi : accs[i]? = some a) (hj : accs[j]? = some b) (hka : a.kind = .write)
    (hkb : b.kind = .write) (hp : a.param = b.param) {l n : Nat}
    (h1 : a.Covers l n) (h2 : b.Covers l n) : False := by
  obtain ⟨-, hwin, hap⟩ := footOk_parts h
  have hma : a ∈ accs := List.mem_of_getElem? hi
  have hmb : b ∈ accs := List.mem_of_getElem? hj
  have hs := (hwin a hma (written_of_mem hma hka)).2 b hmb hp.symm
  have := hap i j a b hij hi hj hka hkb hp
  simp only [VAcc.apart, Bool.or_eq_true, decide_eq_true_eq] at this
  simp only [VAcc.Covers] at h1 h2
  rw [hs] at h2
  generalize a.stride * l = x at h1 h2
  omega

/-- Every access is inside its buffer for each work-item `l < 32`. -/
theorem footOk_inBuf {ps : List Param} {bv : Nat → VBuf} {accs : List VAcc}
    (h : footOk ps bv accs = true) {a : VAcc} (ha : a ∈ accs) {l n : Nat} (hl : l < 32)
    (hc : a.Covers l n) : isPtrAt ps a.param = true ∧ n < (bv a.param).size := by
  obtain ⟨h1, -, -⟩ := footOk_parts h
  obtain ⟨hp, -, hb⟩ := h1 a ha
  simp only [VAcc.inBuf, decide_eq_true_eq] at hb
  refine ⟨hp, ?_⟩
  have : a.stride * l ≤ a.stride * 31 := Nat.mul_le_mul_left _ (by omega)
  simp only [VAcc.Covers] at hc
  omega

/-- The permission of the contract allows every access of the list. -/
def permOk (perm : Nat → Perm) (accs : List VAcc) : Bool :=
  accs.all fun a => (perm a.param).allows a.kind

/-! ## Stores and the observation -/

/-- A store of every work-item `l`: the bytes of `val` at byte `stride * l + off` of buffer
`param`. -/
structure VStore where
  param : Nat
  stride : Nat
  off : Nat
  val : VExpr
  deriving DecidableEq, Repr

namespace VStore

/-- The number of bytes. -/
def size (s : VStore) : Nat := s.val.width / 8

/-- The footprint. -/
def acc (s : VStore) : VAcc := ⟨s.param, .write, s.stride, s.off, s.size⟩

/-- The value is well formed and a whole number of bytes. -/
def wf (ps : List Param) (s : VStore) : Bool := s.val.wf ps && decide (s.val.width % 8 = 0)

/-- The work-item and the byte of the value that land on byte `n` of buffer `k`, if the store
covers it: `n = stride * l + off + j` with `l < 32` and `j < size`. A store with stride 0 covers
nothing (it is outside the class, `footOk`). -/
def hit (s : VStore) (k n : Nat) : Option (Nat × Nat) :=
  if s.param = k ∧ 0 < s.stride ∧ n / s.stride < 32 ∧ s.off ≤ n % s.stride ∧
      n % s.stride < s.off + s.size then
    some (n / s.stride, n % s.stride - s.off)
  else none

end VStore

/-- The environment of work-item `l`. -/
def laneEnv (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (l : Nat) : VEnv :=
  { mem := mem, arg := args, lane := l }

/-- **Byte `n` of buffer `k` after the stores** (module docstring): the first store that covers
it gives the byte, in the environment of its work-item; else the launch byte. -/
def outByte (stores : List VStore) (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32)
    (k n : Nat) : BitVec 8 :=
  match stores.findSome? (fun s => (s.hit k n).map fun lj => (s, lj)) with
  | some (s, l, j) => BitVec.ofNat 8 ((s.val.byte j).eval (laneEnv mem args l))
  | none => mem k n

/-- **The property of a join** (module docstring): every byte of every buffer is the same after
the source's stores and after the target's. -/
def VJoinOk (ps : List Param) (bv : Nat → VBuf) (src tgt : List VStore) : Prop :=
  ∀ (mem : Nat → Nat → BitVec 8) (args : Nat → BitVec 32) (k n : Nat), isPtrAt ps k = true →
    n < (bv k).size → outByte src mem args k n = outByte tgt mem args k n

/-- The same stores give the same bytes (the trivial join). -/
theorem VJoinOk.refl (ps : List Param) (bv : Nat → VBuf) (s : List VStore) : VJoinOk ps bv s s :=
  fun _ _ _ _ _ _ => rfl

end RjLLVM.Gen.Vec
