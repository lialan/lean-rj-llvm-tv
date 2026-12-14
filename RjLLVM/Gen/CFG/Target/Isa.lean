-- SPDX-License-Identifier: MIT
-- STUB: the interface of the ISA facts; replaced by the real module.
import RjLLVM.Gen.Target.Facts
import RjLLVM.Gen.CFG.Cond
import RjIsa.Logic.Cdna5.Auto.Branch
import RjIsa.Logic.Cdna5.Auto.Cmpx

set_option maxRecDepth 100000

namespace RjLLVM.Gen.CFG.Target

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Mem RjIsa.Logic RjIsa.Logic.Cdna5
  RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Cdna5.MemLift hiding cfg
open RjLLVM.ISA
open RjIsa.Logic.Cdna5.Lift
open RjIsa.Operand (Write)

attribute [local instance high] RjLLVM.ISA.fillRegs
set_option hygiene false in
local notation "cfg" => @WaveConfig.gfx1250R RjLLVM.ISA.fillRegs

variable {inp : Inputs}

def InstOkE (b : BitVec 64) (code : Array (BitVec 32)) (k n : Nat) (W : WaveState cfg → List Write) : Prop :=
  k < code.size ∧ ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
    XPlainW (W s) ∧ (∀ l, (execOf (issuePost s (W s) n)).getLsbD l = true → l < 32) ∧
    (aluMachine cfg).step b code s = .next (issuePost s (W s) n)

def BrOkT (b : BitVec 64) (code : Array (BitVec 32)) (k n j t : Nat) : Prop :=
  k < code.size ∧ BitVec.ofNat 64 (4 * k) + 4 + (BitVec.ofNat 16 j).signExtend 64 * 4 = BitVec.ofNat 64 (4 * t) ∧
    ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) → (aluMachine cfg).step b code s = .next (brPost s n j)

def wCmpxF (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (s : WaveState cfg) : List Write :=
  wExec (cmpMask ((execOf s).setWidth 32) fun l => P (srcV s a l) (srcV s c l))

def wSaveN1 (D : Nat) (S : SrcK) (s : WaveState cfg) : List Write := [.word (.sgpr D) (s.readCell .execLo), .word .execLo (srcV s S 0)]
def wExecOp (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK) (s : WaveState cfg) : List Write := [.word .execLo (F (srcV s a 0) (srcV s c 0))]

theorem execOf_wCmpxF (s : WaveState cfg) (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (n : Nat) :
    execOf (issuePost s (wCmpxF P a c s) n) =
      (cmpMask ((execOf s).setWidth 32) fun l => P (srcV s a l) (srcV s c l)).setWidth 64 := sorry
theorem sgpr_wCmpxF (s : WaveState cfg) (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (n j : Nat) :
    (issuePost s (wCmpxF P a c s) n).readCell (.sgpr j) = s.readCell (.sgpr j) := sorry
theorem vgpr_wCmpxF (s : WaveState cfg) (P : BitVec 32 → BitVec 32 → Bool) (a c : SrcK) (n r l : Nat) :
    (issuePost s (wCmpxF P a c s) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) := sorry

theorem execOf_wSaveN1 (s : WaveState cfg) (D : Nat) (S : SrcK) (n : Nat) :
    execOf (issuePost s (wSaveN1 D S s) n) = ((srcV s S 0) &&& ~~~((execOf s).setWidth 32)).setWidth 64 := sorry
theorem sgpr_wSaveN1 (s : WaveState cfg) (D : Nat) (S : SrcK) (n j : Nat) (hj : j ≤ 101) :
    (issuePost s (wSaveN1 D S s) n).readCell (.sgpr j) =
      if j = D then (execOf s).setWidth 32 else s.readCell (.sgpr j) := sorry
theorem vgpr_wSaveN1 (s : WaveState cfg) (D : Nat) (S : SrcK) (n r l : Nat) :
    (issuePost s (wSaveN1 D S s) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) := sorry

theorem execOf_wExecOp (s : WaveState cfg) (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK) (n : Nat) :
    execOf (issuePost s (wExecOp F a c s) n) = (F (srcV s a 0) (srcV s c 0)).setWidth 64 := sorry
theorem sgpr_wExecOp (s : WaveState cfg) (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK) (n j : Nat) :
    (issuePost s (wExecOp F a c s) n).readCell (.sgpr j) = s.readCell (.sgpr j) := sorry
theorem vgpr_wExecOp (s : WaveState cfg) (F : BitVec 32 → BitVec 32 → BitVec 32) (a c : SrcK) (n r l : Nat) :
    (issuePost s (wExecOp F a c s) n).readCell (.vgpr r l) = s.readCell (.vgpr r l) := sorry

/-- SALU into an SGPR. -/
theorem sgpr_wSalu (s : WaveState cfg) (D : Nat) (c : Bool) (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32)
    (a b : SrcK) (n j : Nat) (hD : D ≤ 101) :
    (postW s (wSalu (some D) c K a b s) n none).readCell (.sgpr j) =
      if j = D then (K (srcV s a 0) (srcV s b 0) (sccOf s)).1 else s.readCell (.sgpr j) := sorry
theorem vgpr_wSalu (s : WaveState cfg) (D : Nat) (c : Bool) (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32)
    (a b : SrcK) (n r l : Nat) (hD : D ≤ 101) :
    (postW s (wSalu (some D) c K a b s) n none).readCell (.vgpr r l) = s.readCell (.vgpr r l) := sorry
theorem execOf_wSalu (s : WaveState cfg) (D : Nat) (c : Bool) (K : BitVec 32 → BitVec 32 → Bool → BitVec 32 × BitVec 32)
    (a b : SrcK) (n : Nat) (hD : D ≤ 101) :
    execOf (postW s (wSalu (some D) c K a b s) n none) = execOf s := sorry
theorem srcV_execLo (s : WaveState cfg) (l : Nat) : srcV s .execLo l = (execOf s).setWidth 32 := sorry

theorem wm_brPost (s : WaveState cfg) (n j : Nat) : (brPost s n j).vgprWriteMaskView = s.vgprWriteMaskView := sorry

theorem minv_e (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n : Nat} {W : WaveState cfg → List Write} (hI : InstOkE b code k n W)
    (hwm : ∀ l < 32, s.vgprWriteMaskView.getLsbD l = true)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧ MInv inp b code w0 L u (issuePost s (W s) n) M := sorry

theorem minv_brt (hrel : ∀ k, inp.releases k = []) {b : BitVec 64} {code : Array (BitVec 32)}
    {w0 : WaitCounters} {L : Layout} {st : Isa.cdna5.State cfg} {s : WaveState cfg} {M : Bytes}
    {k n j t : Nat} (hB : BrOkT b code k n j t)
    (hJ : MInv inp b code w0 L st s M) (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) :
    ∃ u, (mmachine cfg Table.forms5 inp).step b () st = .next u ∧ MInv inp b code w0 L u (brPost s n j) M := sorry

theorem brPost_pc_taken {b : BitVec 64} {code : Array (BitVec 32)} {k n j t : Nat} (hB : BrOkT b code k n j t)
    {s : WaveState cfg} (hpc : s.pc = b + BitVec.ofNat 64 (4 * k)) (h0 : execOf s = 0) :
    (brPost s n j).pc = b + BitVec.ofNat 64 (4 * t) := sorry

end RjLLVM.Gen.CFG.Target
