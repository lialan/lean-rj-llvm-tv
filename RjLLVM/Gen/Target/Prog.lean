-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Lift.LaneLoad
import RjLLVM.ISA.FillKernel
import RjLLVM.Gen.Spec
import RjIsa.Logic.Cdna5.Auto.Ternary
import RjIsa.Logic.Cdna5.Auto.Lanes
import RjIsa.Logic.Cdna5.Auto.Closer
import RjIsa.Logic.Cdna5.Auto.Vint

/-!
# Elementwise kernels, target side: the body as a program

The body region of an elementwise kernel is a straight-line list of instructions of a fixed set
(`TI`). Each `TI` names the decoded fields the proofs need (destination, sources, SADDR pair,
VGPR offset, offset) and has

* a fact `TI.Ok b code k`: the decoded instruction at word `k` of `code` issues as the
  closed-form step of `RjIsa.Logic.Cdna5.Lift.LaneLoad` (`LoadOk`, `InstOkW`, `LLoadAt`, `LStoreAt`); for a
  given body these facts are closed by evaluation (`RjLLVM.Gen.Target.Facts`, `tgt_facts`);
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
| `nop` | `s_clause`, `s_delay_alu`, `s_wait_xcnt` (no write, no target) |
| `smov` | `s_mov_b64 s[D:D+1], s[S:S+1]` |
| `vmov` | `v_mov_b32_e32 vD, src` |
| `vbin` | `v_xor_b32_e32`, `v_subrev_nc_u32_e32` |
| `vtern` | `v_add3_u32`, `v_lshl_or_b32`, `v_mad_u32` |
| `lload` | `global_load_b32 vD, vV, s[S:S+1] scale_offset` |
| `lstore` | `global_store_b32 vV, vR, s[S:S+1] scale_offset` |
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

/-- The two-source VALU operations (VOP2 encodings). -/
inductive VBin where
  /-- `v_xor_b32_e32`. -/
  | xor
  /-- `v_subrev_nc_u32_e32`: `src1 - src0`. -/
  | subrev
  deriving DecidableEq, Repr

/-- The three-source VALU operations (VOP3 encodings). -/
inductive VTern where
  /-- `v_add3_u32`: `a + b + c`. -/
  | add3
  /-- `v_lshl_or_b32`: `(a << (b & 31)) | c`. -/
  | lshlOr
  /-- `v_mad_u32`: `a * b + c`. -/
  | mad
  deriving DecidableEq, Repr

namespace VBin

/-- The decoder class. -/
def cls : VBin → Nat
  | .xor => 589
  | .subrev => 599

/-- The lane function of the model. -/
def F : VBin → BitVec 32 → BitVec 32 → BitVec 32
  | .xor => (· ^^^ ·)
  | .subrev => lane_subrev_nc_u32

/-- The `rj_arith` entry of the model. -/
def m : VBin → RjArith.Mirror
  | .xor => RjArith.Api.rj_arith_v_xor_b32_w32
  | .subrev => RjArith.Api.rj_arith_v_subrev_nc_u32_w32

theorem mirror : ∀ op : VBin, MirrorB op.m op.F
  | .xor => mirrorB_xor
  | .subrev => mirrorB_subrev_nc_u32

/-- The value as an `LExpr` of the sources' values. -/
def expr : VBin → LExpr → LExpr → Option LExpr
  | .xor, a, b => some (.ac .xor a b)
  | .subrev, a, b => some (.sub b a)

/-- **The lane function of each two-source operation is its `LExpr`.** -/
theorem eval_expr {op : VBin} {a b e : LExpr} (h : op.expr a b = some e) (ρ : Env) :
    e.eval ρ = op.F (a.eval ρ) (b.eval ρ) := by
  cases op <;> simp only [expr, Option.some.injEq] at h <;> subst h
  · rfl
  · show _ - _ = _
    rw [F, lane_subrev_nc_u32_eq]

end VBin

namespace VTern

/-- The decoder class. -/
def cls : VTern → Nat
  | .add3 => 836
  | .lshlOr => 837
  | .mad => 810

/-- The lane function of the model. -/
def F : VTern → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
  | .add3 => lane_add3_u32
  | .lshlOr => lane_lshl_or_b32
  | .mad => lane_mad_u32

/-- The `rj_arith` entry of the model. -/
def m : VTern → RjArith.Mirror
  | .add3 => RjArith.Api.rj_arith_v_add3_u32_w32
  | .lshlOr => RjArith.Api.rj_arith_v_lshl_or_b32_w32
  | .mad => RjArith.Api.rj_arith_v_mad_u32_w32

theorem mirror : ∀ op : VTern, MirrorT op.m 0 op.F
  | .add3 => mirrorT_add3_u32
  | .lshlOr => mirrorT_lshl_or_b32
  | .mad => mirrorT_mad_u32

/-- The value as an `LExpr` of the sources' values; `v_lshl_or_b32` needs a constant shift
amount below `2^32`. -/
def expr : VTern → LExpr → LExpr → LExpr → Option LExpr
  | .add3, a, b, c => some (.ac .add (.ac .add a b) c)
  | .lshlOr, a, .const v, c => if v < 2 ^ 32 then some (.ac .or (.shl a (v % 32)) c) else none
  | .lshlOr, _, _, _ => none
  | .mad, a, b, c => some (.ac .add (.ac .mul a b) c)

theorem toNat_and31 {v : Nat} (hv : v < 2 ^ 32) : (BitVec.ofNat 32 v &&& 31#32).toNat = v % 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
    show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- **The lane function of each three-source operation is its `LExpr`.** -/
theorem eval_expr {op : VTern} {a b c e : LExpr} (h : op.expr a b c = some e) (ρ : Env) :
    e.eval ρ = op.F (a.eval ρ) (b.eval ρ) (c.eval ρ) := by
  cases op
  · simp only [expr, Option.some.injEq] at h
    subst h
    show _ + _ + _ = _
    rw [F, lane_add3_u32_eq]
  · cases b with
    | const v =>
      simp only [expr] at h
      split at h
      · rename_i hv
        simp only [Option.some.injEq] at h
        subst h
        show (a.eval ρ <<< (v % 32)) ||| c.eval ρ = _
        rw [F, lane_lshl_or_b32_eq]
        show _ = (a.eval ρ <<< (BitVec.ofNat 32 v &&& 31#32).toNat) ||| c.eval ρ
        rw [toNat_and31 hv]
      · cases h
    | _ => simp [expr] at h
  · simp only [expr, Option.some.injEq] at h
    subst h
    show _ * _ + _ = _
    rw [F, lane_mad_u32_eq]

end VTern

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
  /-- A two-source VALU operation into `vD`. -/
  | vbin (op : VBin) (n D : Nat) (a b : SrcK)
  /-- A three-source VALU operation into `vD`. -/
  | vtern (op : VTern) (n D : Nat) (a b c : SrcK)
  /-- `global_load_b32 vD, vV, s[S:S+1] scale_offset`. -/
  | lload (n D S V : Nat)
  /-- `global_store_b32 vV, vR, s[S:S+1] scale_offset`. -/
  | lstore (n S V R : Nat)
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
  | .vbin op n D a c => InstOkW b code k n (wBinary D op.F a c) none
  | .vtern op n D a c e => InstOkW b code k n (wTernary D op.F a c e) none
  | .lload n D S V => LLoadAt b code k n D S V 4 0
  | .lstore n S V R => LStoreAt b code k n 1 S V R 4 0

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
  | .vbin op n D a c, s, _ => postW s (wBinary D op.F a c s) n none
  | .vtern op n D a c e, s, _ => postW s (wTernary D op.F a c e s) n none
  | .lload n D S V, s, M => issuePost s (lloadW M (execOf s) (laneAddrs s S V 4 0) D) n
  | .lstore n .., s, _ => issuePost s [] n

/-- The bytes after the instruction. -/
def TI.mem : TI → WaveState cfg → Bytes → Bytes
  | .lstore _ S V R, s, M => lstoreMem M (execOf s) (laneAddrs s S V 4 0) (4 * 1) (laneByte s R)
  | _, _, M => M

/-- The run-time requirement of the step on the counters `w`, the layout `L` and the wave `s`. -/
def TI.Pre (w : WaitCounters) (L : Layout) : TI → WaveState cfg → Prop
  | .sload _ _ _ cnt S off, s => AccessOk L ⟨.read, sA S (off : Int) (Operand.readLoc s), 4 * cnt⟩
  | .wait cls _ imm, _ => (waitT cls imm).satisfied w = true
  | .lload _ _ S V, s => LaneAsc (execOf s) (laneAddrs s S V 4 0) 4 ∧
    ∀ l < 32, (execOf s).getLsbD l = true → AccessOk L ⟨.read, laneAddr s S V 4 0 l, 4⟩
  | .lstore _ S V _, s => LaneAsc (execOf s) (laneAddrs s S V 4 0) (4 * 1) ∧
    ∀ l < 32, (execOf s).getLsbD l = true → AccessOk L ⟨.write, laneAddr s S V 4 0 l, 4 * 1⟩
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
