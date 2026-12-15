-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Vec.TV
import RjLLVM.Gen.Vec.EntrySat
import RjLLVM.Gen.Vec.Target.Tgt
import RjLLVM.Gen.Vec.Target.Log
import RjLLVM.Gen.Vec.Target.Check

/-!
# The target certificate of the vector class

`vtgt_cert`: the target certificate `VTgtCert` (`RjLLVM.Gen.Vec.TV`) of the words `ewText body`
for the contract `c`, with the stores of the target analysis `vTgtAnalyze c.params body`, from
the checks that the generated certificate decides:

* the step facts of the decoded body (`Target.vtgt_body`);
* `c.accsOk` of the analysed accesses (`footOk`, `permOk` and the strides of the contract);
* the size bounds of the entry assumption (the code fits below `ewCodeEnd`, the kernarg segment
  fits in its page).

It composes the three target theorems: `Target.vTgtOk_of_check` (the target obligation),
`vAbiEntry_sat` (the entry assumption is satisfiable) and `Target.vec_contract_log` (the access
log).
-/

namespace RjLLVM.Gen.Vec

open RjLLVM.Gen RjLLVM.Gen.Vec.Target

/-- **The target certificate from the checks of the target** (module docstring). -/
theorem vtgt_cert {c : VContractDesc} {body : Array (BitVec 32)} {sp : VSpec}
    (htgt : vTgtAnalyze c.params body = some sp)
    (hfacts : ∀ P, vTgtDecode body = some P → ∀ b, VBodyFacts b body 0 P)
    (hacc : c.accsOk sp.accs = true)
    (hcs : 4 * (ewText body).size + 128 ≤ ewCodeEnd - ewCodeBase)
    (hks : kargSize c.params ≤ 4096) :
    VTgtCert (ewText body) c sp.stores where
  ok := by
    have hfoot : footOk c.params c.buf sp.accs = true := by
      simp only [VContractDesc.accsOk, Bool.and_eq_true] at hacc
      exact hacc.1.1
    obtain ⟨sp', h', hok⟩ := vTgtOk_of_check (bv := c.buf) hfacts (by rw [htgt]; simp [hfoot])
    rw [htgt, Option.some.injEq] at h'
    exact h' ▸ hok
  sat := fun _ mem args hc => vAbiEntry_sat hcs hks hc mem args
  log := vec_contract_log htgt hfacts hacc

end RjLLVM.Gen.Vec
