-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Spec
import RjIsa.Launch

/-!
# Elementwise kernels: the kernarg bytes and the buffers

`kargBytesOf ps bases args` is the explicit kernarg segment of a parameter list `ps`, as the
launch writes it (`KernargSpec.raw`): parameter `k` at its offset `(kargOffsets ps)[k]`, a pointer
as the 8 little-endian bytes of `bases k`, an `i32` as the 4 little-endian bytes of `args k`, the
alignment padding zero. Its size is `kargSize ps` (`kargBytesOf_size`); `byteAt_kargBytesOf_ptr`
and `byteAt_kargBytesOf_i32` give the bytes of each parameter.

`wordsBuf xs` is a buffer of 32 little-endian words (`RjLLVM.Certificates.Add3Kernel.wordsBuf`,
the same definition). `ptrBufs ps bases bufs` is the buffer list of the launch: for each pointer
parameter `k`, in parameter order, `wordsBuf (bufs k)` at `bases k`.
-/

namespace RjLLVM.Gen

open RjIsa.Launch

/-! ## Kernarg bytes -/

/-- The `n` little-endian bytes of `v`. -/
def leBytes (v n : Nat) : List UInt8 := (List.range n).map fun i => (v >>> (8 * i)).toUInt8

/-- The bytes of parameter `k` of kind `p`. -/
def paramBytes (bases : Nat → Nat) (args : Nat → BitVec 32) (k : Nat) : Param → List UInt8
  | .ptr => leBytes (bases k) 8
  | .i32 => leBytes (args k).toNat 4
  | .rsrc => leBytes (rsrcVal (bases k)) 16

/-- The kernarg bytes of the parameters `ps` (the first is parameter `k`) from offset `o`. -/
def kargListFrom (bases : Nat → Nat) (args : Nat → BitVec 32) : Nat → Nat → List Param → List UInt8
  | _, _, [] => []
  | o, k, p :: ps =>
    List.replicate (alignUp o p.align - o) 0 ++ paramBytes bases args k p ++
      kargListFrom bases args (alignUp o p.align + p.size) (k + 1) ps

/-- The explicit kernarg bytes of the parameter list `ps` (module docstring). -/
def kargBytesOf (ps : List Param) (bases : Nat → Nat) (args : Nat → BitVec 32) : ByteArray :=
  ⟨⟨kargListFrom bases args 0 0 ps⟩⟩

theorem le_alignUp (o : Nat) (p : Param) : o ≤ alignUp o p.align := by
  cases p <;> simp only [alignUp, Param.align] <;> omega

theorem paramBytes_length (bases : Nat → Nat) (args : Nat → BitVec 32) (k : Nat) (p : Param) :
    (paramBytes bases args k p).length = p.size := by
  cases p <;> simp [paramBytes, leBytes, Param.size]

theorem kargListFrom_length (bases : Nat → Nat) (args : Nat → BitVec 32) (ps : List Param) :
    ∀ o k, (kargListFrom bases args o k ps).length + o = kargEndFrom o ps := by
  induction ps with
  | nil => intro o k; simp [kargListFrom, kargEndFrom]
  | cons p ps ih =>
    intro o k
    have h1 := ih (alignUp o p.align + p.size) (k + 1)
    have h2 := le_alignUp o p
    simp only [kargListFrom, kargEndFrom, List.length_append, List.length_replicate,
      paramBytes_length]
    omega

theorem kargBytesOf_size (ps : List Param) (bases : Nat → Nat) (args : Nat → BitVec 32) :
    (kargBytesOf ps bases args).size = kargSize ps := by
  have h := kargListFrom_length bases args ps 0 0
  simp only [Nat.add_zero] at h
  simp [kargBytesOf, ByteArray.size, kargSize, h]

theorem le_kargOffsetsFrom (ps : List Param) :
    ∀ (o j off : Nat), (kargOffsetsFrom o ps)[j]? = some off → o ≤ off := by
  induction ps with
  | nil => intro o j off h; simp [kargOffsetsFrom] at h
  | cons p ps ih =>
    intro o j off h
    have h2 := le_alignUp o p
    cases j with
    | zero => simp [kargOffsetsFrom] at h; omega
    | succ j =>
      simp only [kargOffsetsFrom, List.getElem?_cons_succ] at h
      have := ih _ j off h
      omega

theorem le_kargEndFrom (ps : List Param) : ∀ o, o ≤ kargEndFrom o ps := by
  induction ps with
  | nil => intro o; simp [kargEndFrom]
  | cons p ps ih =>
    intro o
    have h1 := ih (alignUp o p.align + p.size)
    have h2 := le_alignUp o p
    simp only [kargEndFrom]
    omega

theorem kargOffsetsFrom_add_size (ps : List Param) :
    ∀ (o j : Nat) (p : Param) (off : Nat), ps[j]? = some p → (kargOffsetsFrom o ps)[j]? = some off →
      off + p.size ≤ kargEndFrom o ps := by
  induction ps with
  | nil => intro o j p off h; simp at h
  | cons q ps ih =>
    intro o j p off hp ho
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp ho
      simp only [kargOffsetsFrom, List.getElem?_cons_zero, Option.some.injEq] at ho
      subst hp; subst ho
      have := le_kargEndFrom ps (alignUp o q.align + q.size)
      simp only [kargEndFrom]
      omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp
      simp only [kargOffsetsFrom, List.getElem?_cons_succ] at ho
      simpa [kargEndFrom] using ih _ j p off hp ho

/-- A parameter's bytes end at or before `kargSize ps`. -/
theorem kargOffsets_le {ps : List Param} {j : Nat} {p : Param} {off : Nat} (hp : ps[j]? = some p)
    (ho : (kargOffsets ps)[j]? = some off) : off + p.size ≤ kargSize ps :=
  kargOffsetsFrom_add_size ps 0 j p off hp ho

/-- Byte `i` of parameter `j` of `ps` (the first is parameter `k`), at its offset. -/
theorem kargListFrom_getElem? (bases : Nat → Nat) (args : Nat → BitVec 32) (ps : List Param) :
    ∀ o k j p off i, ps[j]? = some p → (kargOffsetsFrom o ps)[j]? = some off → i < p.size →
      (kargListFrom bases args o k ps)[off - o + i]? = (paramBytes bases args (k + j) p)[i]? := by
  induction ps with
  | nil => intro o k j p off i h; simp at h
  | cons q ps ih =>
    intro o k j p off i hp ho hi
    have h2 := le_alignUp o q
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      simp only [kargOffsetsFrom, List.getElem?_cons_zero, Option.some.injEq] at ho
      subst ho
      simp only [kargListFrom, List.append_assoc, Nat.add_zero]
      rw [List.getElem?_append_right (by simp), List.length_replicate,
        show alignUp o q.align - o + i - (alignUp o q.align - o) = i by omega,
        List.getElem?_append_left (by rw [paramBytes_length]; exact hi)]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hp
      simp only [kargOffsetsFrom, List.getElem?_cons_succ] at ho
      have hle := le_kargOffsetsFrom ps _ j off ho
      have ih' := ih (alignUp o q.align + q.size) (k + 1) j p off i hp ho hi
      simp only [kargListFrom, List.append_assoc]
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
        List.getElem?_append_right (by rw [paramBytes_length]; omega), paramBytes_length,
        show off - o + i - (alignUp o q.align - o) - q.size =
          off - (alignUp o q.align + q.size) + i by omega, ih',
        show k + 1 + j = k + (j + 1) by omega]

theorem byteAt_mk (l : List UInt8) (i : Nat) : byteAt ⟨⟨l⟩⟩ i = (l[i]?.getD 0).toNat := by
  unfold byteAt
  rw [show (ByteArray.mk ⟨l⟩)[i]? = (Array.mk l)[i]? from rfl]
  simp

theorem leBytes_getElem? {v n i : Nat} (hi : i < n) :
    (leBytes v n)[i]? = some (v >>> (8 * i)).toUInt8 := by
  simp [leBytes, hi]

/-- Byte `i` of pointer parameter `j` is byte `i` of `bases j`. -/
theorem byteAt_kargBytesOf_ptr {ps : List Param} {j off i : Nat} (bases : Nat → Nat)
    (args : Nat → BitVec 32) (hp : ps[j]? = some .ptr) (ho : (kargOffsets ps)[j]? = some off)
    (hi : i < 8) :
    byteAt (kargBytesOf ps bases args) (off + i) = (bases j >>> (8 * i)) % 256 := by
  have h := kargListFrom_getElem? bases args ps 0 0 j .ptr off i hp ho hi
  simp only [Nat.sub_zero, Nat.zero_add] at h
  rw [kargBytesOf, byteAt_mk, h]
  simp [paramBytes, leBytes_getElem? hi]

/-- Byte `i` of `i32` parameter `j` is byte `i` of `args j`. -/
theorem byteAt_kargBytesOf_i32 {ps : List Param} {j off i : Nat} (bases : Nat → Nat)
    (args : Nat → BitVec 32) (hp : ps[j]? = some .i32) (ho : (kargOffsets ps)[j]? = some off)
    (hi : i < 4) :
    byteAt (kargBytesOf ps bases args) (off + i) = ((args j).toNat >>> (8 * i)) % 256 := by
  have h := kargListFrom_getElem? bases args ps 0 0 j .i32 off i hp ho hi
  simp only [Nat.sub_zero, Nat.zero_add] at h
  rw [kargBytesOf, byteAt_mk, h]
  simp [paramBytes, leBytes_getElem? hi]

/-- Byte `i` of buffer resource parameter `j` is byte `i` of the V# `rsrcVal (bases j)`. -/
theorem byteAt_kargBytesOf_rsrc {ps : List Param} {j off i : Nat} (bases : Nat → Nat)
    (args : Nat → BitVec 32) (hp : ps[j]? = some .rsrc) (ho : (kargOffsets ps)[j]? = some off)
    (hi : i < 16) :
    byteAt (kargBytesOf ps bases args) (off + i) = (rsrcVal (bases j) >>> (8 * i)) % 256 := by
  have h := kargListFrom_getElem? bases args ps 0 0 j .rsrc off i hp ho hi
  simp only [Nat.sub_zero, Nat.zero_add] at h
  rw [kargBytesOf, byteAt_mk, h]
  simp [paramBytes, leBytes_getElem? hi]

/-! ## Buffers -/

/-- 32 words as 128 little-endian bytes (`RjLLVM.Certificates.Add3Kernel.wordsBuf`). -/
def wordsBuf (xs : Fin 32 → BitVec 32) : ByteArray :=
  ⟨Array.ofFn (n := 128) fun n => ((xs ⟨n.val / 4, by omega⟩).toNat >>> (8 * (n.val % 4))).toUInt8⟩

theorem wordsBuf_size (xs : Fin 32 → BitVec 32) : (wordsBuf xs).size = 128 := by
  simp [wordsBuf, ByteArray.size]

theorem byteAt_ofFn (f : Fin 128 → Nat) {n : Nat} (hn : n < 128) :
    byteAt ⟨Array.ofFn (n := 128) fun k => (f k).toUInt8⟩ n = f ⟨n, hn⟩ % 256 := by
  unfold byteAt
  rw [show (ByteArray.mk (Array.ofFn (n := 128) fun k => (f k).toUInt8))[n]? =
    (Array.ofFn (n := 128) fun k => (f k).toUInt8)[n]? from rfl]
  simp [hn]

theorem byteAt_wordsBuf (xs : Fin 32 → BitVec 32) {n : Nat} (hn : n < 128) :
    byteAt (wordsBuf xs) n = ((xs ⟨n / 4, by omega⟩).toNat >>> (8 * (n % 4))) % 256 := by
  unfold wordsBuf
  rw [byteAt_ofFn (fun k => (xs ⟨k.val / 4, by omega⟩).toNat >>> (8 * (k.val % 4))) hn]

/-- The buffers of the launch: `wordsBuf (bufs k)` at `bases k` for each pointer parameter `k`,
in parameter order. -/
def ptrBufs (ps : List Param) (bases : Nat → Nat) (bufs : Nat → Fin 32 → BitVec 32) :
    List (Nat × ByteArray) :=
  ps.zipIdx.filterMap fun (p, k) => if p.isPtr then some (bases k, wordsBuf (bufs k)) else none

theorem mem_ptrBufs {ps : List Param} {bases : Nat → Nat} {bufs : Nat → Fin 32 → BitVec 32}
    {x : Nat × ByteArray} :
    x ∈ ptrBufs ps bases bufs ↔ ∃ k, isPtrAt ps k = true ∧ x = (bases k, wordsBuf (bufs k)) := by
  simp only [ptrBufs, List.mem_filterMap, List.mem_zipIdx_iff_getElem?, isPtrAt]
  constructor
  · rintro ⟨⟨p, k⟩, hk, hx⟩
    simp only at hk hx
    cases p <;> simp [Param.isPtr] at hx
    · exact ⟨k, by simp [hk, Param.isPtr], hx.symm⟩
    · exact ⟨k, by simp [hk, Param.isPtr], hx.symm⟩
  · rintro ⟨k, hk, rfl⟩
    cases h : ps[k]? with
    | none => simp [h] at hk
    | some p =>
      cases p with
      | ptr => exact ⟨(.ptr, k), h, by simp [Param.isPtr]⟩
      | rsrc => exact ⟨(.rsrc, k), h, by simp [Param.isPtr]⟩
      | i32 => simp [h, Param.isPtr] at hk

end RjLLVM.Gen
