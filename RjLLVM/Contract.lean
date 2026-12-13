-- SPDX-License-Identifier: MIT

/-!
# Contracts

A contract is the set of logical inputs a result speaks about, with a witness that the set is
not empty (`contract_sat` of the plan): a result over an empty contract would be vacuous. The
witness is part of the structure, so no result can be stated over an unsatisfiable contract.
-/

namespace RjLLVM

/-- A satisfiable predicate on inputs `α`. -/
structure Contract (α : Type) where
  holds : α → Prop
  sat : ∃ x, holds x

end RjLLVM
