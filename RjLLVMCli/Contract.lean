-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVMCli.Verdict
import RjLLVMCli.Obl

/-!
# Contract files

A contract file is a JSON object. `checkContract` rejects a contract that has no satisfying
launch (`contractUnsat`) or does not have the expected form (`malformed`). It does not decide
whether the contract is supported: `prove` compares it with the registry's canonical contract.

Fields (all checked when present):

* `kernel`: string, required;
* `device`: object; `wave_size` is 32 or 64;
* `grid`, `workgroup`: arrays of three positive integers, required; each workgroup dimension is
  at most the grid dimension;
* `args`: array of objects with distinct `name`s and a `kind`. A `global_buffer` has a positive
  `size_bytes`, an `align` that is a power of two, and a `no_overlap` list of `code_object`,
  `kernarg` or other buffer names (not its own name). A `buffer_resource` (`ptr addrspace(8)`) is
  a buffer seen through its V#: the same fields and a `descriptor` object with a positive
  `num_records`;
* `pairwise_disjoint`: names of distinct buffers whose sizes fit together in 2^64 bytes;
* `no_concurrent_writers`, `no_volatile_atomic_barrier_lds`: booleans;
* `pre`: the definedness obligations (`RjLLVMCli.Obl`): an array of objects with a string
  `text` and a string `lean`, the obligation in the canonical Lean form of `rjtv contract`.
-/

open Lean

namespace RjLLVMCli

/-- Removes trailing zeros from the decimal representation of numbers, so that `128` and
`128.0` are equal. Object keys are already sorted by `Json`. -/
partial def normJson : Json → Json
  | .num n =>
    let rec go (m : Int) (e : Nat) : JsonNumber :=
      if e > 0 && m % 10 == 0 then go (m / 10) (e - 1) else ⟨m, e⟩
    .num (go n.mantissa n.exponent)
  | .arr xs => .arr (xs.map normJson)
  | .obj kvs => Json.mkObj (kvs.toList.map fun (k, v) => (k, normJson v))
  | j => j

/-- A natural number; `128.0` is accepted as `128`. -/
def natOf? (j : Json) : Except String Nat :=
  match normJson j with
  | .num ⟨m, 0⟩ => if m ≥ 0 then .ok m.toNat else .error "negative number"
  | _ => .error "not a natural number"

/-- Equality of JSON values after `normJson`. -/
def jsonEquiv (a b : Json) : Bool :=
  (normJson a).compress == (normJson b).compress

private def unsat (w : String) : Except InvalidReason Unit := throw (.contractUnsat w)
private def bad (w : String) : Except InvalidReason Unit := throw (.malformed w)

private def field? (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

private def dims (j : Json) (k : String) : Except InvalidReason (List Nat) := do
  let some v := field? j k | throw (.contractUnsat s!"contract has no {k}")
  let .ok xs := v.getArr? | throw (.malformed s!"{k} is not an array")
  unless xs.size == 3 do throw (.malformed s!"{k} does not have three dimensions")
  let ns ← xs.toList.mapM fun x => match natOf? x with
    | .ok n => pure n
    | .error _ => throw (.malformed s!"{k} has an entry that is not a natural number")
  if ns.any (· == 0) then throw (.contractUnsat s!"{k} has a zero dimension")
  return ns

private def isPow2 (n : Nat) : Bool := n > 0 && n &&& (n - 1) == 0

structure BufInfo where
  name : String
  size : Nat

/-- Checks the form and the satisfiability of a contract. Returns the kernel name. -/
def checkContract (j : Json) : Except InvalidReason String := do
  let .ok kvs := j.getObj? | throw (.malformed "the contract is not a JSON object")
  if kvs.isEmpty then throw (.contractUnsat "the contract is empty")
  let some kj := field? j "kernel" | throw (.malformed "the contract has no kernel")
  let .ok kernel := kj.getStr? | throw (.malformed "the contract kernel is not a string")
  if let some d := field? j "device" then
    if let some w := field? d "wave_size" then
      match natOf? w with
      | .ok 32 | .ok 64 => pure ()
      | _ => unsat "device.wave_size is not 32 or 64"
  let grid ← dims j "grid"
  let wg ← dims j "workgroup"
  for (g, w) in grid.zip wg do
    if w > g then unsat "a workgroup dimension is larger than the grid dimension"
  let mut names : List String := []
  let mut bufs : List BufInfo := []
  if let some a := field? j "args" then
    let .ok args := a.getArr? | throw (.malformed "args is not an array")
    for arg in args do
      let some nj := field? arg "name" | throw (.malformed "an argument has no name")
      let .ok name := nj.getStr? | throw (.malformed "an argument name is not a string")
      if names.contains name then bad s!"argument {name} occurs twice"
      names := names ++ [name]
      let some kindJ := field? arg "kind" | throw (.malformed s!"argument {name} has no kind")
      let .ok kind := kindJ.getStr? | throw (.malformed s!"argument {name}: kind is not a string")
      if kind == "buffer_resource" then
        let some dj := field? arg "descriptor" |
          throw (.malformed s!"buffer resource {name} has no descriptor")
        let some nr := field? dj "num_records" |
          throw (.malformed s!"buffer resource {name}: the descriptor has no num_records")
        match natOf? nr with
        | .ok 0 => unsat s!"buffer resource {name}: num_records is 0"
        | .ok _ => pure ()
        | .error _ => bad s!"buffer resource {name}: num_records is not a natural number"
      if kind == "global_buffer" || kind == "buffer_resource" then
        let size ← match (field? arg "size_bytes").map (natOf? ·) with
          | (none : Option (Except String Nat)) => throw (.contractUnsat s!"buffer {name} has no size_bytes")
          | some (Except.error _) => throw (.malformed s!"buffer {name}: size_bytes is not a natural number")
          | some (Except.ok n) => pure n
        if size == 0 then unsat s!"buffer {name} has size 0"
        if let some al := field? arg "align" then
          match natOf? al with
          | .ok n => unless isPow2 n do unsat s!"buffer {name}: align {n} is not a power of two"
          | .error _ => bad s!"buffer {name}: align is not a natural number"
        bufs := bufs ++ [({ name := name, size := size } : BufInfo)]
  let bufNames := bufs.map (·.name)
  if let some a := field? j "args" then
    if let .ok args := a.getArr? then
      for arg in args do
        let some (Except.ok name) := (field? arg "name").map (·.getStr?) | continue
        let some ov := field? arg "no_overlap" | continue
        let .ok xs := ov.getArr? | throw (.malformed s!"argument {name}: no_overlap is not an array")
        for x in xs do
          let .ok s := x.getStr? | throw (.malformed s!"argument {name}: no_overlap entry is not a string")
          if s == name then unsat s!"buffer {name} must not overlap itself"
          unless s == "code_object" || s == "kernarg" || bufNames.contains s do
            bad s!"argument {name}: no_overlap names an unknown object {s}"
  if let some pd := field? j "pairwise_disjoint" then
    let .ok xs := pd.getArr? | throw (.malformed "pairwise_disjoint is not an array")
    let mut seen : List String := []
    let mut total := 0
    for x in xs do
      let .ok s := x.getStr? | throw (.malformed "pairwise_disjoint entry is not a string")
      let some b := bufs.find? (·.name == s) |
        throw (.malformed s!"pairwise_disjoint names an unknown buffer {s}")
      if seen.contains s then unsat s!"pairwise_disjoint lists buffer {s} twice"
      seen := seen ++ [s]
      total := total + b.size
    if total > 2 ^ 64 then unsat "the disjoint buffers do not fit in a 64-bit address space"
  for k in ["no_concurrent_writers", "no_volatile_atomic_barrier_lds"] do
    if let some b := field? j k then
      unless (b.getBool?).toOption.isSome do bad s!"{k} is not a boolean"
  if let .error m := preOf j then bad s!"the contract's {m}"
  return kernel

end RjLLVMCli
