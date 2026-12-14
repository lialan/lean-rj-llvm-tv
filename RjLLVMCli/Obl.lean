-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVM.Gen.Source.Analyze
import RjLLVMCli.Emit

/-!
# The definedness obligations in the contract

A kernel of the class with definedness obligations (`RjLLVM.Gen.Source.srcAnalyzeX`, the class
`AsmClaimObl` of `RjLLVM.Strict.AsmClaim`) is defined only on the inputs on which every
obligation holds in every work-item. The obligations are the precondition `pre` of the contract
descriptor (`RjLLVM.Strict.ContractDesc.pre`), and the contract JSON states them in the field
`pre`: a list of entries

```json
{ "text": "add nsw of b[l] and a[l] is not poison in every work-item l (no signed overflow)",
  "lean": "(.bin (.add false true) (.buf 2) (.buf 1))" }
```

`text` is for a person (`oblText`: the parameter names of the source, `l` the work-item ID);
`lean` is the obligation as a Lean term of type `RjLLVM.Gen.Source.Obl` (`Obl.toLean`). `rjtv`
reads the Lean form back with `parseObl?`, which accepts only the canonical text that
`Obl.toLean` prints (no other Lean text reaches a certificate). `rjtv prove` requires that the
contract states exactly the canonical obligations of the source, in order.

`oblsSat` is the check `RjLLVM.Strict.oblsSatB` of the certificate (the obligations hold in
every work-item on the all-zero buffers and arguments), computed here to give a reason before
the Lean run; the certificate checks `oblsSatB` again in the kernel.
-/

open Lean
open LeanNanoLlvm.AST
open RjLLVM.Gen RjLLVM.Gen.Source

namespace RjLLVMCli

/-! ## Lean text -/

/-- An integer binary operation with its flags, as a Lean term. -/
def IntBinaryOp.toLean : IntBinaryOp → String
  | .add nuw nsw => s!"(.add {nuw} {nsw})"
  | .sub nuw nsw => s!"(.sub {nuw} {nsw})"
  | .mul nuw nsw => s!"(.mul {nuw} {nsw})"
  | .shl nuw nsw => s!"(.shl {nuw} {nsw})"
  | .udiv e => s!"(.udiv {e})"
  | .sdiv e => s!"(.sdiv {e})"
  | .lshr e => s!"(.lshr {e})"
  | .ashr e => s!"(.ashr {e})"
  | .urem => ".urem"
  | .srem => ".srem"
  | .and => ".and"
  | .or d => s!"(.or {d})"
  | .xor => ".xor"

/-- An obligation as a Lean term of type `RjLLVM.Gen.Source.Obl`. -/
def Obl.toLean : Obl → String
  | .bin op a b => s!"(.bin {IntBinaryOp.toLean op} {LExpr.toLean a} {LExpr.toLean b})"
  | .notMin a => s!"(.notMin {LExpr.toLean a})"

def oblsLean (obls : List Obl) : String := "[" ++ ", ".intercalate (obls.map Obl.toLean) ++ "]"

/-! ## Reading the Lean text back -/

/-- An s-expression of the printed terms. -/
inductive SX where
  | atom (s : String)
  | list (xs : List SX)
  deriving Inhabited

/-- The tokens: `(`, `)` and the words between them. -/
def sxTokens (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  for c in s.toList do
    if c == '(' || c == ')' || c.isWhitespace then
      if cur != "" then out := out.push cur
      cur := ""
      if c == '(' then out := out.push "("
      if c == ')' then out := out.push ")"
    else cur := cur.push c
  if cur != "" then out := out.push cur
  return out.toList

mutual
/-- One s-expression from the tokens, and the rest. -/
partial def sxParse : List String → Option (SX × List String)
  | "(" :: ts => sxList #[] ts
  | ")" :: _ => none
  | t :: ts => some (.atom t, ts)
  | [] => none

/-- The rest of a list, after its `(`. -/
partial def sxList (acc : Array SX) : List String → Option (SX × List String)
  | ")" :: r => some (.list acc.toList, r)
  | [] => none
  | ts => do
    let (x, r) ← sxParse ts
    sxList (acc.push x) r
end

def sxNat? : SX → Option Nat
  | .atom s => s.toNat?
  | _ => none

def sxBool? : SX → Option Bool
  | .atom "true" => some true
  | .atom "false" => some false
  | _ => none

def ACOp.ofLean? : String → Option ACOp
  | ".add" => some .add
  | ".mul" => some .mul
  | ".and" => some .and
  | ".or" => some .or
  | ".xor" => some .xor
  | ".smin" => some .smin
  | ".smax" => some .smax
  | ".umin" => some .umin
  | ".umax" => some .umax
  | _ => none

partial def LExpr.ofSX? : SX → Option LExpr
  | .list [.atom ".buf", n] => (sxNat? n).map .buf
  | .list [.atom ".arg", n] => (sxNat? n).map .arg
  | .list [.atom ".lane"] => some .lane
  | .list [.atom ".const", n] => (sxNat? n).map .const
  | .list [.atom ".ac", .atom o, a, b] => do
    pure (.ac (← ACOp.ofLean? o) (← LExpr.ofSX? a) (← LExpr.ofSX? b))
  | .list [.atom ".sub", a, b] => do pure (.sub (← LExpr.ofSX? a) (← LExpr.ofSX? b))
  | .list [.atom ".not", a] => (LExpr.ofSX? a).map .not
  | .list [.atom ".shl", a, k] => do pure (.shl (← LExpr.ofSX? a) (← sxNat? k))
  | .list [.atom ".lshr", a, k] => do pure (.lshr (← LExpr.ofSX? a) (← sxNat? k))
  | .list [.atom ".ashr", a, k] => do pure (.ashr (← LExpr.ofSX? a) (← sxNat? k))
  | .list [.atom ".shlv", a, b] => do pure (.shlv (← LExpr.ofSX? a) (← LExpr.ofSX? b))
  | .list [.atom ".lshrv", a, b] => do pure (.lshrv (← LExpr.ofSX? a) (← LExpr.ofSX? b))
  | .list [.atom ".ashrv", a, b] => do pure (.ashrv (← LExpr.ofSX? a) (← LExpr.ofSX? b))
  | .list [.atom ".bld", k, c] => do pure (.bld (← sxNat? k) (← sxNat? c))
  | _ => none

def IntBinaryOp.ofSX? : SX → Option IntBinaryOp
  | .list [.atom ".add", a, b] => do pure (.add (← sxBool? a) (← sxBool? b))
  | .list [.atom ".sub", a, b] => do pure (.sub (← sxBool? a) (← sxBool? b))
  | .list [.atom ".mul", a, b] => do pure (.mul (← sxBool? a) (← sxBool? b))
  | .list [.atom ".shl", a, b] => do pure (.shl (← sxBool? a) (← sxBool? b))
  | .list [.atom ".udiv", e] => (sxBool? e).map .udiv
  | .list [.atom ".sdiv", e] => (sxBool? e).map .sdiv
  | .list [.atom ".lshr", e] => (sxBool? e).map .lshr
  | .list [.atom ".ashr", e] => (sxBool? e).map .ashr
  | .list [.atom ".or", d] => (sxBool? d).map .or
  | .atom ".urem" => some .urem
  | .atom ".srem" => some .srem
  | .atom ".and" => some .and
  | .atom ".xor" => some .xor
  | _ => none

def Obl.ofSX? : SX → Option Obl
  | .list [.atom ".bin", op, a, b] => do
    pure (.bin (← IntBinaryOp.ofSX? op) (← LExpr.ofSX? a) (← LExpr.ofSX? b))
  | .list [.atom ".notMin", a] => (LExpr.ofSX? a).map .notMin
  | _ => none

/-- **The obligation of a Lean text**: only the canonical text of `Obl.toLean` is accepted (the
text read back and printed again is the same string). -/
def parseObl? (s : String) : Option Obl := do
  let (x, rest) ← sxParse (sxTokens s)
  unless rest.isEmpty do failure
  let o ← Obl.ofSX? x
  if Obl.toLean o == s then some o else none

/-! ## Text for a person -/

def sgnText (c : Nat) : String :=
  let c := c % 2 ^ 32
  if c ≥ 2 ^ 31 then s!"-{2 ^ 32 - c}" else toString c

/-- An expression with the parameter names `names`; `l` is the work-item ID. -/
def LExpr.text (names : List String) : LExpr → String
  | .buf k => s!"{(names[k]?).getD s!"p{k}"}[l]"
  | .arg k => (names[k]?).getD s!"p{k}"
  | .lane => "l"
  | .const c => sgnText c
  | .ac o a b =>
    let x := LExpr.text names a
    let y := LExpr.text names b
    match o with
    | .add => s!"({x} + {y})"
    | .mul => s!"({x} * {y})"
    | .and => s!"({x} & {y})"
    | .or => s!"({x} | {y})"
    | .xor => s!"({x} ^ {y})"
    | .smin => s!"smin({x}, {y})"
    | .smax => s!"smax({x}, {y})"
    | .umin => s!"umin({x}, {y})"
    | .umax => s!"umax({x}, {y})"
  | .sub a b => s!"({LExpr.text names a} - {LExpr.text names b})"
  | .not a => s!"~{LExpr.text names a}"
  | .shl a k => s!"({LExpr.text names a} << {k})"
  | .lshr a k => s!"({LExpr.text names a} >>u {k})"
  | .ashr a k => s!"({LExpr.text names a} >>s {k})"
  | .shlv a b => s!"({LExpr.text names a} << {LExpr.text names b})"
  | .lshrv a b => s!"({LExpr.text names a} >>u {LExpr.text names b})"
  | .ashrv a b => s!"({LExpr.text names a} >>s {LExpr.text names b})"
  | .bld k c => s!"buffer_load({(names[k]?).getD s!"p{k}"}, 4 * l + {c})"

/-- The overflow condition of the flags `nuw`, `nsw`. -/
def ovfText (nuw nsw : Bool) : String :=
  match nuw, nsw with
  | true, true => "no unsigned and no signed overflow"
  | true, false => "no unsigned overflow"
  | _, _ => "no signed overflow"

def flagsText (nuw nsw : Bool) : String :=
  s!"{if nuw then " nuw" else ""}{if nsw then " nsw" else ""}"

/-- The LLVM name of the operation with its flags, and the condition that makes it defined. -/
def opText : IntBinaryOp → String × String
  | .add nuw nsw => (s!"add{flagsText nuw nsw}", ovfText nuw nsw)
  | .sub nuw nsw => (s!"sub{flagsText nuw nsw}", ovfText nuw nsw)
  | .mul nuw nsw => (s!"mul{flagsText nuw nsw}", ovfText nuw nsw)
  | .shl nuw nsw => (s!"shl{flagsText nuw nsw}",
      "the shift amount is below 32" ++ (if nuw || nsw then s!"; {ovfText nuw nsw}" else ""))
  | .lshr e => (s!"lshr{if e then " exact" else ""}",
      "the shift amount is below 32" ++ (if e then "; no set bit is shifted out" else ""))
  | .ashr e => (s!"ashr{if e then " exact" else ""}",
      "the shift amount is below 32" ++ (if e then "; no set bit is shifted out" else ""))
  | .or d => (s!"or{if d then " disjoint" else ""}", "the operands have no common set bit")
  | .udiv e => (s!"udiv{if e then " exact" else ""}", "defined")
  | .sdiv e => (s!"sdiv{if e then " exact" else ""}", "defined")
  | .urem => ("urem", "defined")
  | .srem => ("srem", "defined")
  | .and => ("and", "defined")
  | .xor => ("xor", "defined")

/-- **The text of an obligation** for a person. -/
def oblText (names : List String) : Obl → String
  | .bin op a b =>
    let (o, why) := opText op
    let conj := match op with
      | .shl .. | .lshr _ | .ashr _ => "by"
      | _ => "and"
    s!"{o} of {LExpr.text names a} {conj} {LExpr.text names b} is not poison in every work-item l \
({why})"
  | .notMin a => s!"{LExpr.text names a} is not -2147483648 in every work-item l (llvm.abs.i32 \
with is_int_min_poison)"

/-- The `pre` entries of the contract JSON. -/
def preJson (names : List String) (obls : List Obl) : Json :=
  Json.arr (obls.toArray.map fun o =>
    Json.mkObj [("text", Json.str (oblText names o)), ("lean", Json.str (Obl.toLean o))])

/-- The obligations of the `pre` field of a contract JSON object (`[]`: the field is absent). -/
def preOf (cj : Json) : Except String (List Obl) := do
  let some p := (cj.getObjVal? "pre").toOption | return []
  let .ok xs := p.getArr? | throw "pre is not an array"
  let mut out : Array Obl := #[]
  let mut i := 0
  for x in xs do
    let .ok l := x.getObjValAs? String "lean" |
      throw s!"pre entry {i} has no Lean form (a string field lean)"
    let .ok _ := x.getObjValAs? String "text" |
      throw s!"pre entry {i} has no text (a string field text)"
    let some o := parseObl? l |
      throw s!"pre entry {i}: the Lean form {l.quote} is not an obligation in the canonical \
form that rjtv contract prints"
    out := out.push o
    i := i + 1
  return out.toList

/-! ## The satisfiability check -/

/-- `RjLLVM.Strict.oblsSatB`: every obligation holds in every work-item on the all-zero buffers
and arguments. -/
def oblsSat (obls : List Obl) : Bool :=
  (List.finRange 32).all fun l => obls.all fun o => o.holds (laneEnv (fun _ _ => 0) (fun _ => 0) l)

end RjLLVMCli
