-- SPDX-License-Identifier: MIT
import RjLLVM.Gen.CFG.Source.Analyze
import RjLLVM.Gen.CFG.Target.Analyze
import RjLLVMCli.Gen

/-!
# Lean text of the control-flow class

Printers for the certificate modules of the control-flow class (`RjLLVM.Gen.CFG`): the source
specification `CFSpec` (`CExpr`, `BExpr`, `CmpP`) and the result of the body analysis
`CTgtResult` (the items `CI`, the EXEC writers `XK`, the mask operations `SOp`, the SALU operations
`SAOp`). As for the other
printers (`RjLLVMCli.Emit`), the certificate states its facts about these terms and the kernel
checks them: a wrong printer gives a failed check (UNKNOWN), never a wrong VERIFIED.
-/

open RjLLVM.Gen RjLLVM.Gen.CFG RjLLVM.Gen.CFG.Target

namespace RjLLVMCli

def CmpP.toLean : CmpP → String
  | .eq => ".eq" | .ne => ".ne" | .ult => ".ult" | .ule => ".ule" | .ugt => ".ugt"
  | .uge => ".uge" | .slt => ".slt" | .sle => ".sle" | .sgt => ".sgt" | .sge => ".sge"

def BExpr.toLean : BExpr → String
  | .tt => "(.tt)"
  | .ff => "(.ff)"
  | .cmp p a b => s!"(.cmp {CmpP.toLean p} {LExpr.toLean a} {LExpr.toLean b})"
  | .not a => s!"(.not {BExpr.toLean a})"
  | .and a b => s!"(.and {BExpr.toLean a} {BExpr.toLean b})"
  | .or a b => s!"(.or {BExpr.toLean a} {BExpr.toLean b})"
  | .xor a b => s!"(.xor {BExpr.toLean a} {BExpr.toLean b})"

def CExpr.toLean : CExpr → String
  | .leaf e => s!"(.leaf {LExpr.toLean e})"
  | .ite c a b => s!"(.ite {BExpr.toLean c} {CExpr.toLean a} {CExpr.toLean b})"
  | .unk => "(.unk)"
  | .fold b body =>
    s!"(.fold \{ x := {b.x}, cnt := {LExpr.toLean b.cnt}, init := {LExpr.toLean b.init}, \
step := {LExpr.toLean b.step} } {CExpr.toLean body})"

def CFSpec.toLean (sp : CFSpec) : String :=
  let ps := ", ".intercalate (sp.params.map Param.toLean)
  s!"(\{ params := [{ps}], out := {sp.out}, val := {CExpr.toLean sp.val} } : \
RjLLVM.Gen.CFG.CFSpec)"

def CSOp.toLean : RjLLVM.Gen.CFG.Target.SOp → String
  | .mov => ".mov" | .and => ".and" | .or => ".or" | .xor => ".xor" | .andn1 => ".andn1"

def SAOp.toLean : SAOp → String
  | .addI => ".addI" | .subI => ".subI" | .addU => ".addU" | .subU => ".subU"
  | .minI => ".minI" | .maxI => ".maxI" | .minU => ".minU" | .maxU => ".maxU"

def boolLean : Bool → String
  | true => "true"
  | false => "false"

def XK.toLean : XK → String
  | .cmpx p a c => s!"(.cmpx {CmpP.toLean p} {SrcK.toLean a} {SrcK.toLean c})"
  | .saven1 D S => s!"(.saven1 {D} {SrcK.toLean S})"
  | .sexec op a c => s!"(.sexec {CSOp.toLean op} {SrcK.toLean a} {SrcK.toLean c})"

def optNatLean : Option Nat → String
  | none => "none"
  | some n => s!"(some {n})"

def CI.toLean : CI → String
  | .ti i => s!"(.ti {TI.toLean i})"
  | .smask op n D a c => s!"(.smask {CSOp.toLean op} {n} {D} {SrcK.toLean a} {SrcK.toLean c})"
  | .xe n x => s!"(.xe {n} {XK.toLean x})"
  | .brz n j t => s!"(.brz {n} {j} {t})"
  | .vcmp p n D a c =>
    s!"(.vcmp {CmpP.toLean p} {n} {optNatLean D} {SrcK.toLean a} {SrcK.toLean c})"
  | .cnd n r a c x => s!"(.cnd {n} {r} {SrcK.toLean a} {SrcK.toLean c} {optNatLean x})"
  | .scmp p sg n a c =>
    s!"(.scmp {CmpP.toLean p} {boolLean sg} {n} {SrcK.toLean a} {SrcK.toLean c})"
  | .sarith op n D a c => s!"(.sarith {SAOp.toLean op} {n} {D} {SrcK.toLean a} {SrcK.toLean c})"
  | .brc cls n j t => s!"(.brc {cls} {n} {j} {t})"

def CTgtResult.toLean (r : CTgtResult) : String :=
  let prog := ",\n      ".intercalate (r.prog.map CI.toLean)
  s!"
  \{ out := {r.out},
    val := {CExpr.toLean r.val},
    kargRead := {r.kargRead},
    loads := {natListLean r.loads},
    prog := [
      {prog}] }"

end RjLLVMCli
