-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Target.Analyze
import RjLLVM.Gen.Target.Facts
import RjLLVM.ISA.Add3Body

/-!
# Elementwise kernels, target side: the analysis is sound

`run_sound`: if the abstract interpretation `AState.run` of a list of instructions succeeds, then
on a wave and bytes that the abstract state describes (`Rel`), the run-time requirements of the
list hold (`TPre`) and the exit wave and bytes that `trun` gives are described by the final
abstract state. The requirements need the final state's accesses to be allowed (`Bnd`): the
kernarg bytes `[kernAddr, + kmax)`, 128 readable bytes at each loaded pointer, 128 writable bytes
at the stored pointer.

The values are those of the body's entry wave `s0` and the entry bytes `M`:

* `argPtr ps M s0 k`: the 64-bit little-endian pointer at `kernAddr s0 + kargOff ps k`;
* `tgtEnv ps M s0 l`: `buf k` is the dword at `argPtr ps M s0 k + 4 l`, `arg i` the dword at
  `kernAddr s0 + kargOff ps i`, `lane` is `l`.
-/

set_option maxRecDepth 100000

namespace RjLLVM.Gen.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjLLVM.Fill (kernAddr kernAddr_eq dwordByte)
open RjIsa.Verify.MachineMem (DataOk)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

/-! ## The values -/

/-- The kernarg offset of parameter `k`. -/
def kargOff (ps : List Param) (k : Nat) : Nat := (kargOffsets ps).getD k 0

/-- Pointer parameter `k`: the 64-bit little-endian value at `kernAddr s + kargOff ps k`. -/
def argPtr (ps : List Param) (M : Bytes) (s : WaveState cfg) (k : Nat) : BitVec 64 :=
  pack (wordOf M ((kernAddr s).toNat + kargOff ps k + 4)) (wordOf M ((kernAddr s).toNat + kargOff ps k))

/-- The environment of lane `l`: `buf k` is the dword at `argPtr ps M s k + 4 l`, `arg i` the
dword at `kernAddr s + kargOff ps i`, `lane` is `l`. -/
def tgtEnv (ps : List Param) (M : Bytes) (s : WaveState cfg) (l : Nat) : Env where
  buf k := wordOf M ((argPtr ps M s k).toNat + 4 * l)
  arg i := wordOf M ((kernAddr s).toNat + kargOff ps i)
  lane := BitVec.ofNat 32 l
  bword k j := wordOf M ((argPtr ps M s k).toNat + 4 * j)

/-- **The V# of each buffer resource parameter has the contract's shape** in the kernarg bytes:
for parameter `k` at kernarg offset `o`, dword 1 is below `2^25` (base bits 32-56; `num_records`
bits 0-6 are 0), dword 2 is 1 (`num_records = 128`) and dword 3 is 0 (stride 0, no swizzle, no
`OOB_SELECT`, type 0). The base (dwords 0 and 1) is `argPtr ps M s k`. -/
def VSharpOk (ps : List Param) (M : Bytes) (s : WaveState cfg) : Prop :=
  ∀ k, isRsrcAt ps k = true →
    (wordOf M ((kernAddr s).toNat + kargOff ps k + 4)).toNat < 2 ^ 25 ∧
    wordOf M ((kernAddr s).toNat + kargOff ps k + 8) = 1 ∧
    wordOf M ((kernAddr s).toNat + kargOff ps k + 12) = 0

/-- `VSharpOk` holds without buffer resource parameters. -/
theorem vsharpOk_of_noRsrc {ps : List Param} (h : ps.all (fun p => !p.isRsrc) = true) (M : Bytes)
    (s : WaveState cfg) : VSharpOk ps M s := by
  intro k hk
  unfold isRsrcAt at hk
  rcases hp : ps[k]? with _ | p
  · simp [hp] at hk
  · have hm : p ∈ ps := List.mem_of_getElem? hp
    have := List.all_eq_true.1 h p hm
    simp [hp] at hk
    simp [hk] at this

/-! ## The relation -/

/-- The value `v` of an SGPR meets its abstract value. -/
def SVOk (ps : List Param) (M : Bytes) (s0 : WaveState cfg) : SV → BitVec 32 → Prop
  | .kLo, v => v = s0.readCell (.sgpr 0)
  | .kHi, v => v = s0.readCell (.sgpr 1)
  | .karg o, v => v = wordOf M ((kernAddr s0).toNat + o)
  | .val e, v => ∀ l < 32, v = e.eval (tgtEnv ps M s0 l)
  | .unk, _ => True

/-- The wave `t` and bytes `Mt` meet the abstract state `A` (entry wave `s0`, entry bytes `M`). -/
structure Rel (ps : List Param) (M : Bytes) (s0 : WaveState cfg) (A : AState) (t : WaveState cfg)
    (Mt : Bytes) : Prop where
  exec : execOf t = execOf s0
  sg : ∀ j, SVOk ps M s0 (A.sg j) (t.readCell (.sgpr j))
  vg : ∀ r e, A.vg r = some e → ∀ l < 32, t.readCell (.vgpr r l) = e.eval (tgtEnv ps M s0 l)
  mem0 : A.out = none → Mt = M
  mem1 : ∀ p e, A.out = some (p, e) → ∃ (a : Nat → Nat) (byte : Nat → Nat → BitVec 8),
    (∀ l < 32, a l = (argPtr ps M s0 p).toNat + 4 * l) ∧
    (∀ l < 32, ∀ j < 4, byte l j = dwordByte (e.eval (tgtEnv ps M s0 l)) j) ∧
    Mt = lstoreMem M (execOf s0) a 4 byte

/-- The accesses of the abstract state are allowed. -/
structure Bnd (ps : List Param) (L : Layout) (M : Bytes) (s0 : WaveState cfg) (A : AState) :
    Prop where
  karg : AccessOk L ⟨.read, kernAddr s0, A.kmax⟩
  loads : ∀ p ∈ A.loads, AccessOk L ⟨.read, argPtr ps M s0 p, 128⟩
  out : ∀ p e, A.out = some (p, e) → AccessOk L ⟨.write, argPtr ps M s0 p, 128⟩
  /-- The full wave32 EXEC (the buffer instructions' fast path). -/
  exec32 : execOf s0 = 0xFFFFFFFF#64
  rsrc : VSharpOk ps M s0

/-- `A'` extends `A`: more kernarg bytes, more loads, the same store. -/
structure Le (A A' : AState) : Prop where
  kmax : A.kmax ≤ A'.kmax
  loads : ∀ p ∈ A.loads, p ∈ A'.loads
  out : ∀ x, A.out = some x → A'.out = some x

theorem Le.refl (A : AState) : Le A A := ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

theorem Le.trans {A B C : AState} (h1 : Le A B) (h2 : Le B C) : Le A C :=
  ⟨Nat.le_trans h1.kmax h2.kmax, fun p h => h2.loads p (h1.loads p h),
    fun x h => h2.out x (h1.out x h)⟩

theorem accessOk_sub {L : Layout} {k : AccessKind} {a a' : BitVec 64} {n n' d : Nat}
    (h : AccessOk L ⟨k, a, n⟩) (ha : a'.toNat = a.toNat + d) (hd : d + n' ≤ n) :
    AccessOk L ⟨k, a', n'⟩ := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun x hx => ?_⟩
  · show a'.toNat + n' ≤ 2 ^ 64
    have : a.toNat + n ≤ 2 ^ 64 := h1
    omega
  · show DataOk L k (a'.toNat + x)
    have hx' : x < n' := hx
    have := h2 (d + x) (show d + x < n by omega)
    rwa [ha, Nat.add_assoc]

theorem Bnd.of_le {ps : List Param} {L : Layout} {M : Bytes} {s0 : WaveState cfg} {A A' : AState}
    (h : Bnd ps L M s0 A') (hle : Le A A') : Bnd ps L M s0 A :=
  ⟨accessOk_sub h.karg (d := 0) rfl (by have := hle.kmax; omega),
    fun p hp => h.loads p (hle.loads p hp), fun p e he => h.out p e (hle.out _ he), h.exec32,
    h.rsrc⟩

/-! ## Parameters -/

theorem idxAt_spec {want : Param} {o : Nat} :
    ∀ (ps : List Param) (xs : List Nat) (j i : Nat), idxAt want o ps xs j = some i →
      j ≤ i ∧ xs.getD (i - j) 0 = o
  | [], _, _, _, h => by simp [idxAt] at h
  | _ :: _, [], _, _, h => by simp [idxAt] at h
  | p :: ps, x :: xs, j, i, h => by
    simp only [idxAt] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp [hc.2]
    · obtain ⟨h1, h2⟩ := idxAt_spec ps xs (j + 1) i h
      refine ⟨by omega, ?_⟩
      rw [show i - j = (i - (j + 1)) + 1 by omega]
      simpa using h2

theorem paramAt_spec {ps : List Param} {want : Param} {o i : Nat} (h : paramAt ps want o = some i) :
    kargOff ps i = o := by
  have := (idxAt_spec ps (kargOffsets ps) 0 i h).2
  simpa [kargOff] using this

theorem idxAt_param {want : Param} {o : Nat} :
    ∀ (ps : List Param) (xs : List Nat) (j i : Nat), idxAt want o ps xs j = some i →
      j ≤ i ∧ ps[i - j]? = some want
  | [], _, _, _, h => by simp [idxAt] at h
  | _ :: _, [], _, _, h => by simp [idxAt] at h
  | p :: ps, x :: xs, j, i, h => by
    simp only [idxAt] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp [hc.1]
    · obtain ⟨h1, h2⟩ := idxAt_param ps xs (j + 1) i h
      refine ⟨by omega, ?_⟩
      rw [show i - j = (i - (j + 1)) + 1 by omega]
      simpa using h2

theorem paramAt_rsrc {ps : List Param} {o i : Nat} (h : paramAt ps .rsrc o = some i) :
    isRsrcAt ps i = true := by
  have := (idxAt_param ps (kargOffsets ps) 0 i h).2
  simp only [Nat.sub_zero] at this
  simp [isRsrcAt, this, Param.isRsrc]

/-! ## Scalar load addresses -/

theorem ofNat_and_not3 {off : Nat} (h4 : off % 4 = 0) :
    (BitVec.ofNat 64 off &&& ~~~(BitVec.ofNat 64 3)) = BitVec.ofNat 64 off := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat]
  rcases Nat.lt_or_ge i 2 with h | h
  · have : Nat.testBit off i = false := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp [Nat.testBit_zero]; omega
      · rw [show (1 : Nat) = 0 + 1 from rfl, Nat.testBit_succ, Nat.testBit_zero]; simp; omega
    simp [this]
  · have : Nat.testBit 3 i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) h))
    simp [this, hi]

theorem sA_eq {t s0 : WaveState cfg} {S off : Nat}
    (h0 : t.readCell (.sgpr S) = s0.readCell (.sgpr 0))
    (h1 : t.readCell (.sgpr (S + 1)) = s0.readCell (.sgpr 1)) (h4 : off % 4 = 0) :
    sA S (off : Int) (Operand.readLoc t) = kernAddr s0 + BitVec.ofNat 64 off := by
  rw [kernAddr_eq]
  simp only [sA, cellOf_readLoc, h0, h1, smemAddr, BitVec.ofInt_natCast, ofNat_and_not3 h4]
  congr 1
  simp

theorem sA_toNat {t s0 : WaveState cfg} {S off : Nat}
    (h0 : t.readCell (.sgpr S) = s0.readCell (.sgpr 0))
    (h1 : t.readCell (.sgpr (S + 1)) = s0.readCell (.sgpr 1)) (h4 : off % 4 = 0)
    (hb : (kernAddr s0).toNat + off < 2 ^ 64) :
    (sA S (off : Int) (Operand.readLoc t)).toNat = (kernAddr s0).toNat + off := by
  rw [sA_eq h0 h1 h4, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt hb]

/-! ## Lane addresses -/

theorem laneAddr_ptr {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} {S V p : Nat} (hR : Rel ps M s0 A t Mt)
    (hp : ptrAt ps A S = some p) (hV : A.vg V = some .lane)
    (hA : (argPtr ps M s0 p).toNat + 128 ≤ 2 ^ 64) {l : Nat} (hl : l < 32) :
    (laneAddr t S V 4 0 l).toNat = (argPtr ps M s0 p).toNat + 4 * l := by
  have hS := hR.sg S
  have hS1 := hR.sg (S + 1)
  have hv : t.readCell (.vgpr V l) = BitVec.ofNat 32 l := hR.vg V .lane hV l hl
  rcases e1 : A.sg S with _ | _ | o | _ | _ <;> rcases e2 : A.sg (S + 1) with _ | _ | o' | _ | _ <;>
    simp [ptrAt, e1, e2] at hp
  obtain ⟨rfl, hp⟩ := hp
  have hk := paramAt_spec hp
  rw [e1] at hS
  rw [e2] at hS1
  simp only [SVOk] at hS hS1
  have e : laneAddr t S V 4 0 l = argPtr ps M s0 p + BitVec.ofNat 64 l * BitVec.ofNat 64 4 := by
    simp only [laneAddr, argPtr, hk, hS, hS1, hv, RjLLVM.Fill.signExtend_ofNat_lt hl,
      Nat.add_assoc]
    exact BitVec.add_zero _
  rw [e]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have e1 : l % 2 ^ 64 = l := Nat.mod_eq_of_lt (by omega)
  have e2 : 4 % 2 ^ 64 = 4 := rfl
  rw [e1, e2, Nat.mod_eq_of_lt (show l * 4 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## Buffer resources -/

theorem toNat_pack' (h l : BitVec 32) : (pack h l).toNat = h.toNat * 2 ^ 32 + l.toNat := by
  have hh := h.isLt
  have hl := l.isLt
  simp only [pack, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (a := h.toNat) (by omega), Nat.mod_eq_of_lt (a := l.toNat) (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := h.toNat * 2 ^ 32) (by omega), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq]

theorem rsrcAt_spec {ps : List Param} {A : AState} {R k : Nat} (h : rsrcAt ps A R = some k) :
    ∃ o, A.sg R = .karg o ∧ A.sg (R + 1) = .karg (o + 4) ∧ A.sg (R + 2) = .karg (o + 8) ∧
      A.sg (R + 3) = .karg (o + 12) ∧ paramAt ps .rsrc o = some k := by
  unfold rsrcAt at h
  split at h
  · rename_i o o1 o2 o3 e0 e1 e2 e3
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact ⟨o, e0, e1, e2, e3, h⟩
    · cases h
  · cases h

theorem sg_karg {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) {j o : Nat}
    (h : A.sg j = .karg o) : t.readCell (.sgpr j) = wordOf M ((kernAddr s0).toNat + o) := by
  have := hR.sg j
  rw [h] at this
  exact this

/-- **The V# in `s[R:R+3]`** of a buffer resource parameter `k` (`rsrcAt`), under `VSharpOk`:
base `argPtr ps M s0 k`, 128 records, TYPE 0, no swizzle, no `OOB_SELECT`. -/
theorem bres_rsrc {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) (hV : VSharpOk ps M s0) {R k : Nat}
    (h : rsrcAt ps A R = some k) :
    (Buf.bres t R).base = argPtr ps M s0 k ∧ (Buf.bres t R).numRecords = 128 ∧
      (Buf.bres t R).type = 0 ∧ (Buf.bres t R).swizzle = false ∧
      (Buf.bres t R).oobSelect = false := by
  obtain ⟨o, e0, e1, e2, e3, hp⟩ := rsrcAt_spec h
  have hk := paramAt_spec hp
  obtain ⟨h1, h2, h3⟩ := hV k (paramAt_rsrc hp)
  rw [hk] at h1 h2 h3
  have w0 := sg_karg hR e0
  have w1 := sg_karg hR e1
  have w2 := sg_karg hR e2
  have w3 := sg_karg hR e3
  rw [← Nat.add_assoc] at w1 w2 w3
  rw [h2] at w2
  rw [h3] at w3
  have hlt : (wordOf M ((kernAddr s0).toNat + o + 4)).toNat / 2 ^ 25 = 0 := Nat.div_eq_of_lt h1
  have hw0 := (wordOf M ((kernAddr s0).toNat + o)).isLt
  simp only [Buf.bres, Mem.Cdna5.decodeResource, w0, w1, w2, w3]
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [argPtr, hk, toNat_pack', BitVec.toNat_ofNat, Nat.shiftRight_zero]
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  · simp only [Nat.shiftRight_eq_div_pow, hlt]
    decide

/-- The VGPR offset of a buffer access: `4 l + d` (`LExpr.laneOff`). -/
theorem vgpr_laneOff {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) {V d : Nat} {ev : LExpr}
    (hv : A.vg V = some ev) (hd : ev.laneOff = some d) {l : Nat} (hl : l < 32) :
    (t.readCell (.vgpr V l)).toNat = 4 * l + d ∧ d < 128 := by
  rw [hR.vg V ev hv l hl]
  obtain ⟨he, hd'⟩ := LExpr.laneOff_eval (ρ := tgtEnv ps M s0 l) hd hl rfl
  rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, hd'⟩

theorem bvalid_eq {t : WaveState cfg} {R V c l x : Nat} (hn : (Buf.bres t R).numRecords = 128)
    (hv : (t.readCell (.vgpr V l)).toNat = x) :
    Buf.bvalid t R V c l = decide (c + 4 + x ≤ 128) := by
  simp only [Buf.bvalid, hn, hv]

theorem baddr_eq {t : WaveState cfg} {R V c l x : Nat} {P : BitVec 64}
    (hb : (Buf.bres t R).base = P) (hv : (t.readCell (.vgpr V l)).toNat = x)
    (hfit : P.toNat + c + x < 2 ^ 64) (hc : c < 2 ^ 64) :
    Buf.baddr t R V c l = P.toNat + c + x := by
  have hx := (t.readCell (.vgpr V l)).isLt
  simp only [Buf.baddr, hb, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth, hv]
  rw [hv] at hx
  rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem bmask_full {t : WaveState cfg} {R V c : Nat} (h : ∀ l < 32, Buf.bvalid t R V c l = true) :
    Buf.bmask t R V c = 0xFFFFFFFF#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Buf.bmask_getLsbD]
  by_cases h32 : i < 32
  · rw [h i h32, Buf.getLsbD_exec32 h32]
    simp [h32]
  · rw [BitVec.getLsbD_ofNat, show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    simp [h32]

/-! ## Sources -/

theorem sgExpr_eval {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) {j : Nat} {e : LExpr}
    (h : sgExpr ps (A.sg j) = some e) {l : Nat} (hl : l < 32) :
    t.readCell (.sgpr j) = e.eval (tgtEnv ps M s0 l) := by
  have hj := hR.sg j
  rcases e1 : A.sg j with _ | _ | o | e' | _ <;> simp [sgExpr, e1] at h
  · obtain ⟨i, hi, rfl⟩ := h
    rw [e1] at hj
    simp only [SVOk] at hj
    rw [hj]
    simp only [LExpr.eval, tgtEnv, paramAt_spec hi]
  · subst h
    rw [e1] at hj
    exact hj l hl

theorem srcV_eval {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) {a : SrcK} {e : LExpr}
    (h : srcExpr ps A a = some e) {l : Nat} (hl : l < 32) :
    srcV t a l = e.eval (tgtEnv ps M s0 l) := by
  cases a with
  | vgpr r => exact hR.vg r e h l hl
  | sgpr j =>
    rw [srcV_sgpr]
    exact sgExpr_eval hR h hl
  | const v =>
    simp only [srcExpr, Option.some.injEq] at h
    subst h
    simp [LExpr.eval]
  | execLo => simp [srcExpr] at h

theorem ssrcV_eval {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) {a : SrcK} {e : LExpr}
    (h : ssrcExpr ps A a = some e) {l : Nat} (hl : l < 32) :
    srcV t a 0 = e.eval (tgtEnv ps M s0 l) := by
  cases a with
  | vgpr r => simp [ssrcExpr] at h
  | sgpr j =>
    rw [srcV_sgpr]
    exact sgExpr_eval hR h hl
  | const v =>
    simp only [ssrcExpr, Option.some.injEq] at h
    subst h
    simp [LExpr.eval]
  | execLo => simp [ssrcExpr] at h

/-! ## The waves after the steps -/

theorem rel_loads {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) (x : List Nat) :
    Rel ps M s0 { A with loads := x } t Mt :=
  ⟨hR.exec, hR.sg, hR.vg, hR.mem0, hR.mem1⟩

theorem rel_postW_nil {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) (n : Nat) (g : Option WaitTarget) :
    Rel ps M s0 A (postW t [] n g) Mt := by
  refine ⟨?_, fun j => ?_, fun r e he l hl => ?_, hR.mem0, hR.mem1⟩
  · rw [RjLLVM.Fill.execOf_postW' t n g plainW_nil, hR.exec]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact hR.sg j
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_nil]
    exact hR.vg r e he l hl

/-- A VALU write of `F` into `v[D]` on the EXEC lanes. -/
theorem rel_vW {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) {D : Nat} (hD : D < 1024)
    {F : Nat → BitVec 32} {e : LExpr} (hF : ∀ l < 32, F l = e.eval (tgtEnv ps M s0 l)) (n : Nat)
    (g : Option WaitTarget) :
    Rel ps M s0 (A.setV D e)
      (postW t (RjIsa.Logic.Examples.Cdna5.vWrites D (execOf t) F (List.range 32)) n g) Mt := by
  refine ⟨?_, fun j => ?_, fun r e' he l hl => ?_, hR.mem0, hR.mem1⟩
  · rw [RjLLVM.Fill.execOf_postW' t n g (plainW_vWrites_range hD _ _), hR.exec]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
      cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.sg j
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp),
      cellAfter_vWrites_range _ _ _ _ _ hD, hR.exec]
    simp only [AState.setV] at he
    by_cases hr : r = D
    · subst hr
      simp only [ite_true, Option.some.injEq] at he
      subst he
      rw [ite_eq_left ⟨rfl, hl, hex l hl⟩]
      exact hF l hl
    · rw [ite_eq_right hr] at he
      rw [ite_eq_right (fun h => hr h.1.symm)]
      exact hR.vg r e' he l hl

/-- The VALU writes of a VOPD pair: `F1` into `v[D1]` on the EXEC lanes, then `F2` into
`v[D2]`; both values are functions of the wave before the pair. -/
theorem rel_vW2 {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt)
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) {D1 D2 : Nat} (hD1 : D1 < 1024)
    (hD2 : D2 < 1024) {F1 F2 : Nat → BitVec 32} {e1 e2 : LExpr}
    (hF1 : ∀ l < 32, F1 l = e1.eval (tgtEnv ps M s0 l))
    (hF2 : ∀ l < 32, F2 l = e2.eval (tgtEnv ps M s0 l)) (n : Nat) (g : Option WaitTarget) :
    Rel ps M s0 ((A.setV D1 e1).setV D2 e2)
      (postW t (RjIsa.Logic.Examples.Cdna5.vWrites D1 (execOf t) F1 (List.range 32) ++
        RjIsa.Logic.Examples.Cdna5.vWrites D2 (execOf t) F2 (List.range 32)) n g) Mt := by
  refine ⟨?_, fun j => ?_, fun r e' he l hl => ?_, hR.mem0, hR.mem1⟩
  · rw [RjLLVM.Fill.execOf_postW' t n g
      (plainW_append (plainW_vWrites_range hD1 _ _) (plainW_vWrites_range hD2 _ _)), hR.exec]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_append,
      cellAfter_vWrites_other _ _ _ (by simp), cellAfter_vWrites_other _ _ _ (by simp)]
    exact hR.sg j
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), cellAfter_append,
      cellAfter_vWrites_range _ _ _ _ _ hD1, cellAfter_vWrites_range _ _ _ _ _ hD2, hR.exec]
    simp only [AState.setV] at he
    by_cases h2 : r = D2
    · subst h2
      simp only [ite_true, Option.some.injEq] at he
      subst he
      rw [ite_eq_left ⟨rfl, hl, hex l hl⟩]
      exact hF2 l hl
    · rw [ite_eq_right h2] at he
      rw [ite_eq_right (fun h => h2 h.1.symm)]
      by_cases h1 : r = D1
      · subst h1
        simp only [ite_true, Option.some.injEq] at he
        subst he
        rw [ite_eq_left ⟨rfl, hl, hex l hl⟩]
        exact hF1 l hl
      · rw [ite_eq_right h1] at he
        rw [ite_eq_right (fun h => h1 h.1.symm)]
        exact hR.vg r e' he l hl

theorem cellAfter_loadW_vgpr (f : Bytes) (D : Nat) (A : BitVec 64) (r l : Nat) (v : BitVec 32) :
    ∀ cnt, cellAfter (.vgpr r l) (loadW f D cnt A) v = v
  | 0 => rfl
  | cnt + 1 => by
    have e : loadW f D (cnt + 1) A = loadW f D cnt A ++
        [Operand.Write.word (.sgpr (D + cnt)) (wordOf f (A.toNat + 4 * cnt))] := by
      simp [loadW, List.range_succ]
    rw [e, cellAfter_append, cellAfter_loadW_vgpr f D A r l v cnt]
    simp

/-- `s_load` of `cnt` kernarg dwords at byte offset `off` into `s[D ..]`. -/
theorem rel_sload {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} (hR : Rel ps M s0 A t M) {D cnt S off n : Nat} (hD : D + cnt ≤ 128)
    (hA : (sA S (off : Int) (Operand.readLoc t)).toNat = (kernAddr s0).toNat + off) :
    Rel ps M s0 { A with
        sg := fun j => if D ≤ j ∧ j < D + cnt then .karg (off + 4 * (j - D)) else A.sg j,
        kmax := max A.kmax (off + 4 * cnt) }
      (issuePost t (loadW M D cnt (sA S (off : Int) (Operand.readLoc t))) n) M := by
  have hinb : ∀ i < cnt, (Cell.sgpr (D + i)).InBounds cfg := fun i hi =>
    RjLLVM.Add3Kernel.sgpr_inb (by omega)
  refine ⟨?_, fun j => ?_, fun r e he l hl => ?_, hR.mem0, hR.mem1⟩
  · rw [execOf_post' n (plainW_loadW M _ hinb), hR.exec]
  · rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), RjLLVM.Add3Kernel.cellAfter_loadW_sgpr]
    show SVOk ps M s0 (if D ≤ j ∧ j < D + cnt then _ else _) _
    by_cases hj : D ≤ j ∧ j < D + cnt
    · have hinbj : (Cell.sgpr j).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
      simp only [hj, hinbj, and_self, ↓reduceIte, SVOk, hA, Nat.add_assoc]
    · have hn : ¬ (D ≤ j ∧ j < D + cnt ∧ (Cell.sgpr j).InBounds cfg) := fun h => hj ⟨h.1, h.2.1⟩
      simp only [hn, hj, ↓reduceIte]
      exact hR.sg j
  · rw [readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_loadW_vgpr]
    exact hR.vg r e he l hl

theorem plainW_movW' {D S : Nat} (hD : D + 1 ≤ 101) (s : WaveState cfg) : PlainW (movW D S s) :=
  plainW_movW hD s

/-- `s_mov_b64 s[D:D+1], s[S:S+1]`. -/
theorem rel_smov {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) {D S : Nat} (hD : D + 1 ≤ 101) :
    Rel ps M s0 { A with
        sg := fun j => if j = D then A.sg S else if j = D + 1 then A.sg (S + 1) else A.sg j }
      (postW t (movW D S t) 1 none) Mt := by
  refine ⟨?_, fun j => ?_, fun r e he l hl => ?_, hR.mem0, hR.mem1⟩
  · rw [RjLLVM.Fill.execOf_postW' t 1 none (plainW_movW hD t), hR.exec]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp)]
    have hiD : (Cell.sgpr D).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
    have hiD1 : (Cell.sgpr (D + 1)).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
    show SVOk ps M s0 (if j = D then _ else if j = D + 1 then _ else _) _
    simp only [movW, cellAfter_cons_word, cellAfter_nil, Cell.sgpr.injEq]
    by_cases h1 : j = D + 1
    · subst h1
      simp only [hiD1, and_self, ↓reduceIte, show D + 1 ≠ D by omega]
      exact hR.sg (S + 1)
    · by_cases h0 : j = D
      · subst j
        simp only [hiD, and_self, ↓reduceIte, show (D + 1 = D) = False by simp, false_and]
        exact hR.sg S
      · simp only [h0, h1, Ne.symm h0, Ne.symm h1, false_and, ↓reduceIte]
        exact hR.sg j
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp)]
    simp only [movW, cellAfter_cons_word, cellAfter_nil]
    simp only [reduceCtorEq, false_and, ite_false]
    exact hR.vg r e he l hl

/-- The SCC write changes no other cell. -/
theorem cellAfter_writeSccW_ne {x : Cell} (hx : x ≠ .status) (c : Bool) (v : BitVec 32) :
    cellAfter x (RjIsa.Operand.writeSccW c) v = v := by
  simp [RjIsa.Operand.writeSccW, cellAfter_cons_bits, cellAfter_nil, Ne.symm hx]

/-- A SALU write of `op` into `sD` (and SCC, which the relation does not describe). -/
theorem rel_salu {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {A : AState}
    {t : WaveState cfg} {Mt : Bytes} (hR : Rel ps M s0 A t Mt) {op : SOp} {D n : Nat}
    (hD : D ≤ 101) {a c : SrcK} {ea ec e : LExpr} (ha : ssrcExpr ps A a = some ea)
    (hc : ssrcExpr ps A c = some ec) (he : op.expr ea ec = some e) :
    Rel ps M s0 { A with sg := fun j => if j = D then .val e else A.sg j }
      (postW t (wSalu (some D) op.sh.hasScc op.K a c t) n none) Mt := by
  have hw : ∀ x : Cell, x ≠ .status → ∀ v,
      cellAfter x (wSalu (some D) op.sh.hasScc op.K a c t) v =
        cellAfter x [.word (.sgpr D) (op.K (srcV t a 0) (srcV t c 0) (sccOf t)).1] v := by
    intro x hx v
    simp only [wSalu, sWrites, cellAfter_append]
    split
    · simp only [cellAfter_writeSccW_ne hx]
    · simp only [cellAfter_nil]
  have hp := plain_wSalu (d := some D) (by simpa using hD) op.sh.hasScc op.K a c t
  refine ⟨?_, fun j => ?_, fun r e' he' l hl => ?_, hR.mem0, hR.mem1⟩
  · rw [RjLLVM.Fill.execOf_postW' t n none hp, hR.exec]
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), hw _ (by simp)]
    have hiD : (Cell.sgpr D).InBounds cfg := RjLLVM.Add3Kernel.sgpr_inb (by omega)
    show SVOk ps M s0 (if j = D then _ else _) _
    simp only [cellAfter_cons_word, cellAfter_nil, Cell.sgpr.injEq]
    by_cases h0 : j = D
    · subst j
      simp only [hiD, and_self, ↓reduceIte, SVOk]
      intro l hl
      rw [SOp.eval_expr he _ (sccOf t), ssrcV_eval hR ha hl, ssrcV_eval hR hc hl]
    · simp only [h0, Ne.symm h0, false_and, ↓reduceIte]
      exact hR.sg j
  · rw [RjLLVM.Fill.readCell_postW_eq' _ _ _ _ (by simp) (by simp), hw _ (by simp)]
    simp only [cellAfter_cons_word, cellAfter_nil]
    simp only [reduceCtorEq, false_and, ite_false]
    exact hR.vg r e' he' l hl

/-! ## One step -/

theorem le_setV (A : AState) (D : Nat) (e : LExpr) : Le A (A.setV D e) :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

theorem step_le {ps : List Param} {i : TI} {A A' : AState} (h : A.step ps i = some A') : Le A A' := by
  cases i with
  | sload cls n D cnt S off =>
    simp only [AState.step] at h
    split at h
    · split at h
      · cases h
        exact ⟨Nat.le_max_left _ _, fun _ h => h, fun _ h => h⟩
      · cases h
    · cases h
  | wait cls n imm =>
    simp only [AState.step] at h
    split at h
    · cases h; exact Le.refl _
    · cases h
  | nop cls n =>
    simp only [AState.step, Option.some.injEq] at h
    subst h; exact Le.refl _
  | smov D S =>
    simp only [AState.step] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
    · cases h
  | vmov n D a =>
    simp only [AState.step] at h
    split at h
    · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact le_setV _ _ _
    · cases h
  | vbin op n D a c =>
    cases op with
    | un op =>
      simp only [AState.step] at h
      split at h
      · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact le_setV _ _ _
      · cases h
    | s op =>
      simp only [AState.step] at h
      split at h
      · split at h
        · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
        · cases h
      · cases h
    | bin op =>
      simp only [AState.step] at h
      split at h
      · split at h
        · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact le_setV _ _ _
        · cases h
      · cases h
    | dual x y DY aY cY =>
      simp only [AState.step] at h
      split at h
      · split at h
        · split at h
          · cases h
            exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩
          · cases h
        · cases h
      · cases h
  | vtern op n D a c e =>
    simp only [AState.step] at h
    split at h
    · split at h
      · obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact le_setV _ _ _
      · cases h
    · cases h
  | lload n D S V =>
    simp only [AState.step] at h
    split at h
    · split at h
      · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
      · cases h
    · cases h
  | lstore n S V R =>
    simp only [AState.step] at h
    split at h
    · rename_i ho _ _
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨Nat.le_refl _, fun _ h => h, fun x h => by simp [ho] at h⟩
    · cases h
  | bload n D V R c =>
    simp only [AState.step] at h
    split at h
    · split at h
      · split at h
        · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨Nat.le_refl _, fun _ h => List.mem_cons_of_mem _ h, fun _ h => h⟩
        · cases h
      · cases h
    · cases h
  | bstore n V R S c =>
    simp only [AState.step] at h
    split at h
    · rename_i ho _ _
      split at h
      · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨Nat.le_refl _, fun _ h => h, fun x h => by simp [ho] at h⟩
      · cases h
    · cases h

theorem run_le {ps : List Param} : ∀ (P : List TI) {A Af : AState}, A.run ps P = some Af → Le A Af
  | [], A, Af, h => by
    simp only [AState.run, Option.some.injEq] at h
    subst h; exact Le.refl _
  | i :: P, A, Af, h => by
    simp only [AState.run] at h
    split at h
    · rename_i A' hA'
      exact (step_le hA').trans (run_le P h)
    · cases h

theorem step_sound {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {L : Layout}
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) {i : TI} {A A' : AState} {t : WaveState cfg}
    {Mt : Bytes} (h : A.step ps i = some A') (hR : Rel ps M s0 A t Mt) (hB : Bnd ps L M s0 A') :
    i.Pre {} L t ∧ Rel ps M s0 A' (i.wave t Mt) (i.mem t Mt) := by
  cases i with
  | sload cls n D cnt S off =>
    simp only [AState.step] at h
    split at h
    · rename_i e1 e2 e3
      split at h
      · rename_i hc
        cases h
        obtain rfl := hR.mem0 e3
        have h0 : t.readCell (.sgpr S) = s0.readCell (.sgpr 0) := by
          have := hR.sg S; rw [e1] at this; exact this
        have h1 : t.readCell (.sgpr (S + 1)) = s0.readCell (.sgpr 1) := by
          have := hR.sg (S + 1); rw [e2] at this; exact this
        have hk := hB.karg.1
        have hkm : off + 4 * cnt ≤ max A.kmax (off + 4 * cnt) := Nat.le_max_right _ _
        have hk' : (kernAddr s0).toNat + max A.kmax (off + 4 * cnt) ≤ 2 ^ 64 := hk
        have hA := sA_toNat h0 h1 hc.1 (by omega)
        exact ⟨accessOk_sub hB.karg hA (by simpa using hkm), rel_sload hR hc.2.2 hA⟩
      · cases h
    · cases h
  | wait cls n imm =>
    simp only [AState.step] at h
    split at h
    · rename_i hs
      cases h
      exact ⟨hs, rel_postW_nil hR n (some (waitT cls imm))⟩
    · cases h
  | nop cls n =>
    simp only [AState.step, Option.some.injEq] at h
    subst h
    exact ⟨trivial, rel_postW_nil hR n none⟩
  | smov D S =>
    simp only [AState.step] at h
    split at h
    · rename_i hD
      cases h
      exact ⟨trivial, rel_smov hR hD⟩
    · cases h
  | vmov n D a =>
    simp only [AState.step] at h
    split at h
    · rename_i hD
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨trivial, rel_vW hR hex hD (fun l hl => srcV_eval hR he hl) n none⟩
    · cases h
  | vbin op n D a c =>
    cases op with
    | un op =>
      simp only [AState.step] at h
      split at h
      · rename_i hD
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
        dsimp only [TI.wave, TI.mem, VOp.W]
        refine ⟨trivial, rel_vW hR hex hD (fun l hl => ?_) n none⟩
        rw [VUn.eval_expr, srcV_eval hR he hl]
      · cases h
    | s op =>
      simp only [AState.step] at h
      split at h
      · rename_i hD
        split at h
        · rename_i ea ec ha hc
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
          exact ⟨trivial, rel_salu hR hD ha hc he⟩
        · cases h
      · cases h
    | bin op =>
      simp only [AState.step] at h
      split at h
      · rename_i hD
        split at h
        · rename_i ea ec ha hc
          obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
          dsimp only [TI.wave, TI.mem, VOp.W]
          refine ⟨trivial, rel_vW hR hex hD (fun l hl => ?_) n none⟩
          rw [VBin.eval_expr he, srcV_eval hR ha hl, srcV_eval hR hc hl]
        · cases h
      · cases h
    | dual x y DY aY cY =>
      simp only [AState.step] at h
      split at h
      · rename_i hD
        split at h
        · rename_i a1 c1 a2 c2 ha1 hc1 ha2 hc2
          split at h
          · rename_i e1 e2 he1 he2
            cases h
            dsimp only [TI.wave, TI.mem, VOp.W, Dual.wDual, wBinary]
            refine ⟨trivial, rel_vW2 hR hex hD.1 hD.2 (fun l hl => ?_) (fun l hl => ?_) n none⟩
            · rw [DOp.eval_expr he1, srcV_eval hR ha1 hl, srcV_eval hR hc1 hl]
            · rw [DOp.eval_expr he2, srcV_eval hR ha2 hl, srcV_eval hR hc2 hl]
          · cases h
        · cases h
      · cases h
  | vtern op n D a c e =>
    simp only [AState.step] at h
    split at h
    · rename_i hD
      split at h
      · rename_i ea ec ee ha hc he'
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
        refine ⟨trivial, rel_vW hR hex hD (fun l hl => ?_) n none⟩
        rw [VTern.eval_expr he, srcV_eval hR ha hl, srcV_eval hR hc hl, srcV_eval hR he' hl]
      · cases h
    · cases h
  | lload n D S V =>
    simp only [AState.step] at h
    split at h
    · rename_i ho hv
      split at h
      · rename_i hD
        obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain rfl := (hR.mem0 ho).symm
        have hBp := hB.loads p (List.mem_cons_self ..)
        have hA := hBp.1
        have ha := fun l (hl : l < 32) => laneAddr_ptr hR hp hv hA hl
        refine ⟨⟨fun q l hql hl _ _ => ?_, fun l hl _ => ?_⟩, ?_⟩
        · simp only [laneAddrs]
          rw [ha q (by omega), ha l hl]
          omega
        · exact accessOk_sub hBp (ha l hl) (by omega)
        · refine rel_loads (rel_vW hR hex hD (fun l hl => ?_) n none) _
          simp only [laneAddrs, ha l hl, LExpr.eval, tgtEnv]
      · cases h
    · cases h
  | lstore n S V R =>
    simp only [AState.step] at h
    split at h
    · rename_i e ho hv hR'
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain rfl := (hR.mem0 ho).symm
      have hBp := hB.out p e rfl
      have hA := hBp.1
      have ha := fun l (hl : l < 32) => laneAddr_ptr hR hp hv hA hl
      refine ⟨⟨fun q l hql hl _ _ => ?_, fun l hl _ => ?_⟩, ?_⟩
      · simp only [laneAddrs]
        rw [ha q (by omega), ha l hl]
        omega
      · exact accessOk_sub hBp (ha l hl) (by omega)
      · refine ⟨?_, fun j => ?_, fun r e' he l hl => ?_, (fun h => by cases h), fun p' e' he => ?_⟩
        · rw [TI.wave, execOf_post' n plainW_nil, hR.exec]
        · rw [TI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
          exact hR.sg j
        · rw [TI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
          exact hR.vg r e' he l hl
        · simp only [Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine ⟨laneAddrs t S V 4 0, laneByte t R, fun l hl => ha l hl, fun l hl j hj => ?_, ?_⟩
          · simp only [laneByte, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero,
              hR.vg R e hR' l hl, dwordByte]
          · simp only [TI.mem, hR.exec]
    · cases h
  | bload n D V R c =>
    simp only [AState.step] at h
    split at h
    · rename_i ev ho hv
      split at h
      · rename_i d hd
        split at h
        · rename_i hc
          obtain ⟨hD, hc4, hc128⟩ := hc
          obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain rfl := (hR.mem0 ho).symm
          obtain ⟨hbase, hnr, hty, hsw, hoob⟩ := bres_rsrc hR hB.rsrc hk
          have hBk := hB.loads k (List.mem_cons_self ..)
          have hA := hBk.1
          have hA' : (argPtr ps M s0 k).toNat + 128 ≤ 2 ^ 64 := hA
          have hx : execOf t = 0xFFFFFFFF#64 := hR.exec.trans hB.exec32
          have hvo := fun l (hl : l < 32) => vgpr_laneOff hR hv hd hl
          have hval : ∀ l < 32, Buf.bvalid t R V c l = decide (c + 4 + (4 * l + d) ≤ 128) :=
            fun l hl => bvalid_eq hnr (hvo l hl).1
          have hadr : ∀ l < 32, c + 4 + (4 * l + d) ≤ 128 →
              Buf.baddr t R V c l = (argPtr ps M s0 k).toNat + c + (4 * l + d) :=
            fun l hl hin => baddr_eq hbase (hvo l hl).1 (by omega) (by omega)
          refine ⟨⟨⟨hx, hty, hsw, hoob, fun p l hpl hl hp hl' => ?_⟩, fun l hl hvl => ?_⟩, ?_⟩
          · rw [Buf.bmask_getLsbD, hval p (by omega)] at hp
            rw [Buf.bmask_getLsbD, hval l hl] at hl'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp hl'
            rw [hadr p (by omega) hp.2, hadr l hl hl'.2]
            omega
          · rw [hval l hl, decide_eq_true_eq] at hvl
            refine accessOk_sub hBk (d := c + (4 * l + d)) ?_ (by omega)
            rw [BitVec.toNat_ofNat, hadr l hl hvl, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
          · show Rel ps M s0 _ (issuePost t (RjIsa.Logic.Examples.Cdna5.vWrites D 0xFFFFFFFF#64 _
              (List.range 32)) n) M
            rw [← hx]
            refine rel_loads (rel_vW hR hex hD (fun l hl => ?_) n none) _
            simp only [LExpr.eval, tgtEnv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l < 2 ^ 32 by omega),
              hval l hl]
            by_cases hin : c + 4 + (4 * l + d) ≤ 128
            · rw [if_pos (decide_eq_true hin), if_pos (by omega), hadr l hl hin]
              congr 1
              omega
            · rw [if_neg (by simpa using hin), if_neg (by omega)]
        · cases h
      · cases h
    · cases h
  | bstore n V R S c =>
    simp only [AState.step] at h
    split at h
    · rename_i ev e ho hv hS
      split at h
      · rename_i hc
        obtain ⟨hd, rfl⟩ := hc
        obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain rfl := (hR.mem0 ho).symm
        obtain ⟨hbase, hnr, hty, hsw, hoob⟩ := bres_rsrc hR hB.rsrc hk
        have hBk := hB.out k e rfl
        have hA := hBk.1
        have hA' : (argPtr ps M s0 k).toNat + 128 ≤ 2 ^ 64 := hA
        have hx : execOf t = 0xFFFFFFFF#64 := hR.exec.trans hB.exec32
        have hvo := fun l (hl : l < 32) => vgpr_laneOff hR hv hd hl
        have hval : ∀ l < 32, Buf.bvalid t R V 0 l = true := fun l hl => by
          rw [bvalid_eq hnr (hvo l hl).1, decide_eq_true_eq]; omega
        have hadr : ∀ l < 32, Buf.baddr t R V 0 l = (argPtr ps M s0 k).toNat + 4 * l :=
          fun l hl => by rw [baddr_eq hbase (hvo l hl).1 (by omega) (by omega)]; omega
        have hm := bmask_full hval
        refine ⟨⟨⟨hx, hty, hsw, hoob, fun p l hpl hl _ _ => ?_⟩, fun l hl _ => ?_⟩, ?_⟩
        · rw [hadr p (by omega), hadr l hl]
          omega
        · refine accessOk_sub hBk (d := 4 * l) ?_ (by omega)
          rw [BitVec.toNat_ofNat, hadr l hl, Nat.mod_eq_of_lt (by omega)]
        · refine ⟨?_, fun j => ?_, fun r e' he l hl => ?_, (fun h => by cases h), fun p' e' he => ?_⟩
          · rw [TI.wave, execOf_post' n plainW_nil, hR.exec]
          · rw [TI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
            exact hR.sg j
          · rw [TI.wave, readCell_issuePost_eq _ _ _ (by simp) (by simp), cellAfter_nil]
            exact hR.vg r e' he l hl
          · simp only [Option.some.injEq, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            refine ⟨Buf.baddr t R V 0, laneByte t S, fun l hl => hadr l hl, fun l hl j hj => ?_, ?_⟩
            · simp only [laneByte, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero,
                hR.vg S e hS l hl, dwordByte]
            · simp only [TI.mem, hm, ← hB.exec32]
      · cases h
    · cases h

/-! ## The run -/

/-- **The analysis is sound.** -/
theorem run_sound {ps : List Param} {M : Bytes} {s0 : WaveState cfg} {L : Layout}
    (hex : ∀ l < 32, (execOf s0).getLsbD l = true) :
    ∀ (P : List TI) {A Af : AState} {t : WaveState cfg} {Mt : Bytes}, A.run ps P = some Af →
      Rel ps M s0 A t Mt → Bnd ps L M s0 Af →
      TPre {} L P (t, Mt) ∧ Rel ps M s0 Af (trun P (t, Mt)).1 (trun P (t, Mt)).2
  | [], A, Af, t, Mt, h, hR, _ => by
    simp only [AState.run, Option.some.injEq] at h
    subst h
    exact ⟨trivial, hR⟩
  | i :: P, A, Af, t, Mt, h, hR, hB => by
    simp only [AState.run] at h
    split at h
    · rename_i A' hA'
      have hB' : Bnd ps L M s0 A' := hB.of_le (run_le P h)
      obtain ⟨hpre, hR'⟩ := step_sound hex hA' hR hB'
      obtain ⟨hT, hR''⟩ := run_sound hex P h hR' hB
      exact ⟨⟨hpre, hT⟩, hR''⟩
    · cases h

end RjLLVM.Gen.Target
