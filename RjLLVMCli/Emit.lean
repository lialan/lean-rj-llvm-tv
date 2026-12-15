-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.Spec

/-!
# Lean source text for the generated certificate

Printers from the tool's data to Lean terms. The certificate states its facts about these
terms, and the kernel checks them; a wrong printer gives a failed check (`UNKNOWN`), never a
wrong `VERIFIED`.
-/

open RjLLVM.Gen

namespace RjLLVMCli

def ACOp.toLean : ACOp → String
  | .add => ".add"
  | .mul => ".mul"
  | .and => ".and"
  | .or => ".or"
  | .xor => ".xor"
  | .smin => ".smin"
  | .smax => ".smax"
  | .umin => ".umin"
  | .umax => ".umax"

def LExpr.toLean : LExpr → String
  | .buf b => s!"(.buf {b})"
  | .arg i => s!"(.arg {i})"
  | .lane => "(.lane)"
  | .const v => s!"(.const {v})"
  | .ac o a b => s!"(.ac {ACOp.toLean o} {LExpr.toLean a} {LExpr.toLean b})"
  | .sub a b => s!"(.sub {LExpr.toLean a} {LExpr.toLean b})"
  | .not a => s!"(.not {LExpr.toLean a})"
  | .shl a k => s!"(.shl {LExpr.toLean a} {k})"
  | .lshr a k => s!"(.lshr {LExpr.toLean a} {k})"
  | .ashr a k => s!"(.ashr {LExpr.toLean a} {k})"
  | .shlv a b => s!"(.shlv {LExpr.toLean a} {LExpr.toLean b})"
  | .lshrv a b => s!"(.lshrv {LExpr.toLean a} {LExpr.toLean b})"
  | .ashrv a b => s!"(.ashrv {LExpr.toLean a} {LExpr.toLean b})"
  | .bld k c => s!"(.bld {k} {c})"

def Param.toLean : Param → String
  | .ptr => ".ptr"
  | .i32 => ".i32"
  | .rsrc => ".rsrc"

def EWSpec.toLean (sp : EWSpec) : String :=
  let ps := ", ".intercalate (sp.params.map Param.toLean)
  s!"(\{ params := [{ps}], out := {sp.out}, expr := {LExpr.toLean sp.expr} } : RjLLVM.Gen.EWSpec)"

def hexByteLean (b : UInt8) : String :=
  let h := "0123456789abcdef".toList
  s!"0x{h[(b.toNat / 16)]!}{h[(b.toNat % 16)]!}"

/-- A `ByteArray` literal, 16 bytes per row. -/
def byteArrayLean (bs : ByteArray) : String := Id.run do
  let mut rows : Array String := #[]
  let mut i := 0
  while i < bs.size do
    let row := (List.range (min 16 (bs.size - i))).map fun j => hexByteLean (bs.get! (i + j))
    rows := rows.push ("    " ++ ", ".intercalate row)
    i := i + 16
  return "⟨#[\n" ++ ",\n".intercalate rows.toList ++ "]⟩"

/-- An `Array (BitVec 32)` literal. -/
def wordsLean (ws : Array (BitVec 32)) : String :=
  "#[" ++ ", ".intercalate (ws.toList.map fun w => s!"0x{(Nat.toDigits 16 w.toNat).asString}#32") ++ "]"

end RjLLVMCli
