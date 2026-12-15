-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.Target.Run
import RjLLVM.Gen.Target.Check

/-!
# The vector class, target side: the Boolean checks of the step facts

`vtiB code k i`: the decoded checks of one `VTI` at word `k` (the elementwise `tiB`, the local
`vloadB`, `vstoreB`, `pkmaxB`, `cvtu16B`, `cvtbyteB`); `vfactsB`: of a list that covers the code.
`vfacts_of_check` turns them, with the premises that are equalities of functions (`vsemL`,
`vsemR`, the scalar loads' run forms), into `VBodyFacts`. The tactic `vtgt_check` closes
`vTgtDecode body = some P ∧ ∀ b, VBodyFacts b body 0 P` with one `decide +kernel` and one
`kernel_rfl`.
-/

namespace RjLLVM.Gen.Vec.Target

open RjIsa RjIsa.Logic.Cdna5.Auto
open RjLLVM.Gen.Target (TI)
open RjLLVM.Gen.Target.Check (tiB semL1 semR1 semL1_length Sem tiB_sound)

namespace VCheck

/-- The decoded checks of one instruction at word `k`. -/
def vtiB (code : Array (BitVec 32)) (k : Nat) : VTI → Bool
  | .ti i => tiB code k i
  | .gload n D S V sz off => vloadB code k n D S V sz (VTI.io off)
  | .gstore n S V R sz off => vstoreB code k n S V R sz (VTI.io off)
  | .pkmax n D a c => pkmaxB code k n D a c
  | .cvtu16 n D a => cvtu16B code k n D a
  | .cvtbyte N n D a => cvtbyteB code k N n D a

/-- The left sides of the premises that are equalities of functions. -/
def vsemL1 (code : Array (BitVec 32)) (k : Nat) : VTI → List Sem
  | .ti i => semL1 code k i
  | _ => []

/-- The right sides (`vsemL1`). -/
def vsemR1 (code : Array (BitVec 32)) (k : Nat) : VTI → List Sem
  | .ti i => semR1 code k i
  | _ => []

theorem vsemL1_length (code : Array (BitVec 32)) (k : Nat) (i : VTI) :
    (vsemL1 code k i).length = (vsemR1 code k i).length := by
  cases i
  case ti i => exact semL1_length code k i
  all_goals rfl

theorem vtiB_sound {code : Array (BitVec 32)} {k : Nat} {i : VTI} (h : vtiB code k i = true)
    (hs : vsemL1 code k i = vsemR1 code k i) (b : BitVec 64) : VTI.Ok b code k i := by
  cases i with
  | ti i => exact tiB_sound h hs b
  | gload => exact vloadB_sound h b
  | gstore => exact vstoreB_sound h b
  | pkmax => exact pkmaxB_sound h b
  | cvtu16 => exact cvtu16B_sound h b
  | cvtbyte => exact cvtbyteB_sound h b

/-- **The decoded checks of a body** from word `k`. -/
def vfactsB (code : Array (BitVec 32)) : Nat → List VTI → Bool
  | k, [] => k == code.size
  | k, i :: P => vtiB code k i && vfactsB code (k + i.size) P

def vsemL (code : Array (BitVec 32)) : Nat → List VTI → List Sem
  | _, [] => []
  | k, i :: P => vsemL1 code k i ++ vsemL code (k + i.size) P

def vsemR (code : Array (BitVec 32)) : Nat → List VTI → List Sem
  | _, [] => []
  | k, i :: P => vsemR1 code k i ++ vsemR code (k + i.size) P

theorem vfacts_of_check {code : Array (BitVec 32)} {k : Nat} {P : List VTI}
    (h : vfactsB code k P = true) (hs : vsemL code k P = vsemR code k P) (b : BitVec 64) :
    VBodyFacts b code k P := by
  induction P generalizing k with
  | nil =>
    simp only [vfactsB, beq_iff_eq] at h
    subst h
    exact .nil
  | cons i P ih =>
    simp only [vfactsB, Bool.and_eq_true] at h
    simp only [vsemL, vsemR] at hs
    obtain ⟨h1, h2⟩ := List.append_inj hs (vsemL1_length code k i)
    exact .cons (vtiB_sound h.1 h1 b) (ih h.2 h2)

/-- **The decode and the facts of a body from two evaluations.** -/
theorem vtgt_facts_of_check {code : Array (BitVec 32)} {P : List VTI}
    (h : (decide (vTgtDecode code = some P) && vfactsB code 0 P) = true)
    (hs : vsemL code 0 P = vsemR code 0 P) :
    vTgtDecode code = some P ∧ ∀ b, VBodyFacts b code 0 P := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, vfacts_of_check h.2 hs⟩

/-- The decoded checks of the decoded body. -/
def vbodyB (code : Array (BitVec 32)) : Bool :=
  match vTgtDecode code with
  | some P => vfactsB code 0 P
  | none => false

/-- **The facts of the decoded body from two evaluations**: the decode and the decoded checks
(`vbodyB`), and the premises that are equalities of functions of the decoded list. -/
theorem vbody_of_check {code : Array (BitVec 32)} (h : vbodyB code = true)
    (hs : vsemL code 0 ((vTgtDecode code).getD []) = vsemR code 0 ((vTgtDecode code).getD [])) :
    ∀ P, vTgtDecode code = some P → ∀ b, VBodyFacts b code 0 P := by
  intro P hP b
  simp only [vbodyB, hP] at h
  simp only [hP, Option.getD_some] at hs
  exact vfacts_of_check h hs b

end VCheck

/-- **The decode and the facts of a body**: `vTgtDecode body = some P ∧ ∀ b, VBodyFacts b body 0 P`
(`VCheck.vtgt_facts_of_check`): the decode and the decoded checks by one `decide +kernel`, the
premises that are equalities of functions by one `kernel_rfl`. -/
macro "vtgt_check" : tactic => `(tactic| (
  refine VCheck.vtgt_facts_of_check ?h ?hs
  case h => decide +kernel
  case hs => kernel_rfl))

/-- **The facts of the decoded body**: `∀ P, vTgtDecode body = some P → ∀ b, VBodyFacts b body 0 P`
(`VCheck.vbody_of_check`). -/
macro "vtgt_body" : tactic => `(tactic| (
  refine VCheck.vbody_of_check ?h ?hs
  case h => decide +kernel
  case hs => kernel_rfl))

end RjLLVM.Gen.Vec.Target
