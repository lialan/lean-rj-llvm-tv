-- SPDX-License-Identifier: MIT

/-!
# The raw-text manifest of an LLVM module

The parser of lean-nano-llvm drops function attributes, attribute groups, most metadata
attachments, the target triple and some parameter attributes (`writeonly`, `nofree`). A check
after the parse cannot see them. `Manifest.ofText` reads the raw UTF-8 text, before anything is
dropped, into a structured list with line numbers:

* the module fields: `target datalayout`, `target triple`, `source_filename`;
* every `declare` and `define` header: the tokens before the return type (linkage, calling
  convention, return attributes), the return type, the name, each parameter (type, attributes,
  name) and the tokens after the parameter list (`#N` group references, inline attributes);
* the body of every `define`, one entry per instruction line: the opcode, the flags, the
  callees, the call-site tokens and the metadata attachments;
* every attribute group `attributes #N = { ... }`;
* the metadata lines, the globals, the named types and every other top-level line.

`RjLLVM.AttrPolicy` classifies each attribute and field of the manifest, and
`RjLLVM.CheckedModule` checks the module against it.

The format is the one `opt -S` and `llvm-as`/`llvm-dis` write: one top-level entity per line,
a function body up to a line `}`. A line that the scanner does not recognise is kept in `other`;
the checked module rejects it. Nothing here is trusted by a proof: the manifest selects what the
checks look at, and a field the scanner misses is a missing check, never a wrong theorem
(docs/support.md).
-/

namespace RjLLVM.Manifest

/-! ## Tokens -/

/-- Splits `cs` at the characters `sep` that are outside double quotes and at depth 0 of
`()`, `[]`, `{}` and `<>`. The separators are dropped. -/
def splitTopAux (sep : Char → Bool) : List Char → Nat → Bool → List Char → List String →
    List String
  | [], _, _, cur, acc => (String.ofList cur.reverse :: acc).reverse
  | c :: cs, d, q, cur, acc =>
    if q then
      splitTopAux sep cs d (c != '"') (c :: cur) acc
    else if c == '"' then
      splitTopAux sep cs d true (c :: cur) acc
    else if c == '(' || c == '[' || c == '{' || c == '<' then
      splitTopAux sep cs (d + 1) false (c :: cur) acc
    else if c == ')' || c == ']' || c == '}' || c == '>' then
      splitTopAux sep cs (d - 1) false (c :: cur) acc
    else if d == 0 && sep c then
      splitTopAux sep cs d false [] (String.ofList cur.reverse :: acc)
    else
      splitTopAux sep cs d false (c :: cur) acc

def splitTop (sep : Char → Bool) (s : String) : List String :=
  splitTopAux sep s.toList 0 false [] []

def trim (s : String) : String := s.trimAscii.toString

/-- The whitespace-separated tokens of `s` at depth 0 (`range(i32 0, 1024)` and
`memory(argmem: readwrite)` are one token each). -/
def toks (s : String) : List String := (splitTop Char.isWhitespace s).filter (· ≠ "")

/-- The pieces of `s` between the commas at depth 0, trimmed. -/
def pieces (s : String) : List String := (splitTop (· == ',') s).map trim

/-- The characters of `s` after the first occurrence of `pat`, if any. -/
def after? (s pat : String) : Option String :=
  match s.splitOn pat with
  | _ :: rest@(_ :: _) => some (pat.intercalate rest)
  | _ => none

/-- The part of `s` before the first occurrence of `pat` (all of `s` if none). -/
def before (s pat : String) : String := (s.splitOn pat).headD s

def takeWhile (p : Char → Bool) (s : String) : String := String.ofList (s.toList.takeWhile p)

def isNameChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$' || c == '-'

/-- The text inside the parentheses that open at the start of `cs`, and the text after them.
`none` if `cs` does not start with `(` or the parenthesis is not closed. -/
def parenAux : List Char → Nat → Bool → List Char → Option (List Char × List Char)
  | [], _, _, _ => none
  | c :: cs, d, q, cur =>
    if q then parenAux cs d (c != '"') (c :: cur)
    else if c == '"' then parenAux cs d true (c :: cur)
    else if c == '(' then parenAux cs (d + 1) false (c :: cur)
    else if c == ')' then
      if d == 0 then some (cur.reverse, cs) else parenAux cs (d - 1) false (c :: cur)
    else parenAux cs d false (c :: cur)

def paren? (s : String) : Option (String × String) :=
  match s.toList with
  | '(' :: cs => (parenAux cs 0 false []).map fun (a, b) => (String.ofList a, String.ofList b)
  | _ => none

/-- `"key"="value"` → `(key, some value)`; `"key"` → `(key, none)`; `none` for an unquoted
token. -/
def quoted? (t : String) : Option (String × Option String) :=
  match t.toList with
  | '"' :: cs =>
    let k := cs.takeWhile (· != '"')
    let rest := (cs.dropWhile (· != '"')).drop 1
    match rest with
    | [] => some (String.ofList k, none)
    | '=' :: '"' :: vs => some (String.ofList k, some (String.ofList (vs.takeWhile (· != '"'))))
    | _ => some (String.ofList k, some (String.ofList rest))
  | _ => none

/-- Joins `align N`, `alignstack(N)`-style pairs: the attribute `align` takes the next token. -/
def joinAlign : List String → List String
  | "align" :: n :: rest => s!"align {n}" :: joinAlign rest
  | t :: rest => t :: joinAlign rest
  | [] => []

/-! ## Headers -/

/-- A parameter of a `declare` or `define`. -/
structure Param where
  ty : String
  attrs : List String
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- The header of a `declare` or `define`. -/
structure Header where
  line : Nat
  name : String
  /-- The tokens between `declare`/`define` and the return type: linkage, visibility, calling
  convention, return attributes. -/
  pre : List String
  retTy : String
  params : List Param
  /-- The tokens after the parameter list, without `{`, `#N` and quoted attributes. -/
  post : List String
  groups : List Nat
  /-- The inline function attributes (quoted ones and the unquoted ones in `post` are both in
  `post`/`inlineQuoted`). -/
  inlineQuoted : List String
  deriving Repr, Inhabited

def parseParam (p : String) : Param :=
  let ts := joinAlign (toks p)
  let (ty, rest) := match ts with
    | "ptr" :: a :: rest => if a.startsWith "addrspace(" then (s!"ptr {a}", rest) else ("ptr", a :: rest)
    | t :: rest => (t, rest)
    | [] => ("", [])
  match rest.getLast? with
  | some n => if n.startsWith "%" then ⟨ty, rest.dropLast, (n.drop 1).toString⟩ else ⟨ty, rest, ""⟩
  | none => ⟨ty, [], ""⟩

/-- The header of the line `l` (`define …` or `declare …`), numbered `n`. -/
def parseHeader (n : Nat) (l : String) : Option Header := do
  let afterKw := ((toks l).drop 1)
  let _ ← afterKw.head?
  let headText := before l "@"
  let rest ← after? l "@"
  let name := takeWhile isNameChar rest
  let tail := (rest.drop name.length).trimAsciiStart.toString
  let (ps, post) ← paren? tail
  let preToks := joinAlign ((toks headText).drop 1)
  -- The return type: the last token, or the last two for `ptr addrspace(N)`.
  let (pre, retTy) := match preToks.reverse with
    | a :: "ptr" :: r => if a.startsWith "addrspace(" then (r.reverse, s!"ptr {a}") else
        ((a :: "ptr" :: r).reverse.dropLast, a)
    | a :: r => (r.reverse, a)
    | [] => ([], "")
  let params := if trim ps == "" then [] else (pieces ps).map parseParam
  let postToks := (joinAlign (toks post)).filter (· ≠ "{")
  let groups := postToks.filterMap fun t =>
    if t.startsWith "#" then (t.drop 1).toString.toNat? else none
  guard (groups.length == (postToks.filter (·.startsWith "#")).length)
  let quotedAttrs := postToks.filter (·.startsWith "\"")
  let others := postToks.filter fun t => !t.startsWith "#" && !t.startsWith "\""
  pure { line := n, name, pre, retTy, params, post := others, groups, inlineQuoted := quotedAttrs }

/-! ## Instructions -/

/-- One instruction line of a body. -/
structure Inst where
  line : Nat
  text : String
  /-- The opcode (`store`, `load`, `call`, `getelementptr`, ...). -/
  opcode : String
  /-- The tokens after the opcode that are flags or keywords (`nneg`, `inbounds`, `nsw`,
  `volatile`, `atomic`, fast-math flags, `tail`). -/
  flags : List String
  /-- The direct callee of a call with a complete argument list. -/
  callee? : Option String
  /-- The tokens after the argument list of a call: `#N` and inline call-site attributes. -/
  callAttrs : List String
  /-- The tokens between `call` and the callee, other than the return type: calling convention,
  fast-math flags, return attributes. -/
  callPre : List String
  /-- The metadata attachments: the kinds `k` of `, !k !N`. -/
  metadata : List String
  deriving Repr, Inhabited

/-- The words that are flags or keywords of an instruction (not operands). -/
def flagWords : List String :=
  ["nsw", "nuw", "exact", "disjoint", "nneg", "inbounds", "nusw", "inrange", "samesign",
   "volatile", "atomic", "fast", "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc",
   "tail", "musttail", "notail", "unordered", "monotonic", "acquire", "release", "acq_rel",
   "seq_cst", "weak"]

/-- An integer vector type token `<n x iw>` (`w` 8, 16 or 32): the operand and result type of the
vector min/max intrinsics of the vector class (`RjLLVM.Gen.Vec.Source`). -/
def isIntVecTok (t : String) : Bool :=
  t.startsWith "<" && t.endsWith ">" &&
    match (((t.drop 1).dropEnd 1).toString.splitOn " ").filter (· ≠ "") with
    | [n, "x", e] => n.toNat?.isSome && (e == "i8" || e == "i16" || e == "i32")
    | _ => false

def parseInst (n : Nat) (l : String) : Inst :=
  let t := trim l
  let ps := pieces t
  let first := (ps.headD "")
  -- An SSA assignment need not have spaces around '='. Ignore '=' inside quoted names.
  let rhs := if first.startsWith "%" then
    match splitTop (· == '=') first with
    | _ :: rest@(_ :: _) => "=".intercalate rest
    | _ => first
    else first
  let ts := toks rhs
  -- `tail call`: the opcode is the first token that is not a call marker.
  let markers := ts.takeWhile (fun w => w == "tail" || w == "musttail" || w == "notail")
  let ts' := ts.drop markers.length
  let opcode := ts'.headD ""
  let afterOp := ts'.drop 1
  let flags := markers ++ (afterOp.filter fun w => flagWords.contains w ||
    w.startsWith "syncscope(")
  let md := (ps.drop 1).filterMap fun p =>
    if p.startsWith "!" then some (takeWhile (fun c => c != ' ' && c != '\t') (p.drop 1).toString)
    else none
  -- Read the name and the attributes from the same complete direct call.
  let call? : Option (String × List String × List String) := do
    guard (opcode == "call" && md.length == ps.length - 1)
    let [pre, rest] := splitTop (· == '@') rhs | none
    let name := takeWhile isNameChar rest
    guard (!name.isEmpty)
    let (args, post) ← paren? (rest.drop name.length).trimAsciiStart.toString
    -- The parser discards some argument attributes (e.g. returned). Accept only
    -- the unadorned type and operand of a supported intrinsic argument.
    guard (trim args == "" || (pieces args).all fun arg =>
      match toks arg with
      | ["i32", _] | ["i1", _] | ["ptr", "addrspace(1)", _] | ["ptr", "addrspace(8)", _] => true
      | [t, _] => isIntVecTok t
      | _ => false)
    -- Supported intrinsics return i32, void or an integer vector (`<n x iw>`, one token).
    let preT := (toks pre).drop (markers.length + 1)
    guard (preT.getLast? == some "i32" || preT.getLast? == some "void" ||
      (preT.getLast?.map isIntVecTok).getD false)
    return (name, toks post, preT.dropLast)
  let (callee?, callAttrs, callPre) := match call? with
    | some (name, attrs, pre) => (some name, attrs, pre)
    | none => (none, [], [])
  { line := n, text := t, opcode, flags, callee?, callAttrs, callPre, metadata := md }

/-! ## The manifest -/

structure Define where
  header : Header
  body : List Inst
  deriving Repr, Inhabited

structure Manifest where
  dataLayout : List (Nat × String) := []
  triple : List (Nat × String) := []
  sourceFilename : List Nat := []
  decls : List Header := []
  defs : List Define := []
  /-- `attributes #N = { ... }`: the line, `N` and the attributes. -/
  groups : List (Nat × Nat × List String) := []
  /-- Lines that start with `!`. -/
  metadata : List (Nat × String) := []
  /-- Global variables (`@g = ...`). -/
  globals : List (Nat × String) := []
  /-- Named types (`%T = type ...`). -/
  types : List (Nat × String) := []
  /-- Header lines that do not parse (`define`/`declare` without a parameter list). -/
  badHeaders : List (Nat × String) := []
  /-- Every other non-empty, non-comment top-level line. -/
  other : List (Nat × String) := []
  /-- A `define` without its closing `}`. -/
  unclosed : List Nat := []
  deriving Repr, Inhabited

/-- A block label line. -/
def labelInst (n : Nat) (l : String) : Inst :=
  { line := n, text := l, opcode := "label", flags := [], callee? := none, callAttrs := [],
    callPre := [], metadata := [] }

/-- The value of `key = "value"`. -/
def quotedValue (l : String) : String :=
  match after? l "\"" with
  | some r => before r "\""
  | none => ""

/-- The attributes of `attributes #N = { ... }`. -/
def parseGroup (l : String) : Option (Nat × List String) := do
  let rest ← after? l "attributes #"
  let n ← (takeWhile Char.isDigit rest).toNat?
  let body ← after? rest "{"
  let parts := body.splitOn "}"
  let inner := if parts.length ≥ 2 then "}".intercalate parts.dropLast else body
  pure (n, joinAlign (toks inner))

/-- The manifest of the module text. Lines are numbered from 1. -/
def ofText (text : String) : Manifest := Id.run do
  let mut m : Manifest := {}
  let mut cur : Option (Header × Array Inst) := none
  let mut n := 0
  for raw in text.splitOn "\n" do
    n := n + 1
    let l := trim raw
    match cur with
    | some (h, body) =>
      let l := trim ((splitTop (· == ';') l).headD "")
      if l == "}" then
        m := { m with defs := m.defs ++ [⟨h, body.toList⟩] }
        cur := none
      else if l == "" || l.startsWith ";" then
        pure ()
      else if l.endsWith ":" && !(l.startsWith "%") && (l.splitOn " ").length == 1 then
        -- a block label
        cur := some (h, body.push (labelInst n l))
      else
        cur := some (h, body.push (parseInst n l))
    | none =>
      if l == "" || l.startsWith ";" then pure ()
      else if l.startsWith "target datalayout" then
        m := { m with dataLayout := m.dataLayout ++ [(n, quotedValue l)] }
      else if l.startsWith "target triple" then
        m := { m with triple := m.triple ++ [(n, quotedValue l)] }
      else if l.startsWith "source_filename" then
        m := { m with sourceFilename := m.sourceFilename ++ [n] }
      else if l.startsWith "declare " then
        match parseHeader n l with
        | some h => m := { m with decls := m.decls ++ [h] }
        | none => m := { m with badHeaders := m.badHeaders ++ [(n, l)] }
      else if l.startsWith "define " then
        match parseHeader n l with
        | some h =>
          if l.endsWith "}" then
            m := { m with badHeaders := m.badHeaders ++ [(n, l)] }
          else
            cur := some (h, #[])
        | none => m := { m with badHeaders := m.badHeaders ++ [(n, l)] }
      else if l.startsWith "attributes #" then
        match parseGroup l with
        | some (g, as) => m := { m with groups := m.groups ++ [(n, g, as)] }
        | none => m := { m with other := m.other ++ [(n, l)] }
      else if l.startsWith "!" then
        m := { m with metadata := m.metadata ++ [(n, l)] }
      else if l.startsWith "@" then
        m := { m with globals := m.globals ++ [(n, l)] }
      else if l.startsWith "%" && (after? l "= type").isSome then
        m := { m with types := m.types ++ [(n, l)] }
      else
        m := { m with other := m.other ++ [(n, l)] }
  if let some (h, _) := cur then m := { m with unclosed := m.unclosed ++ [h.line] }
  return m

/-- The `#N` references of a call-site token list. -/
def groupRefs (ts : List String) : List Nat :=
  ts.filterMap fun t => if t.startsWith "#" then (t.drop 1).toString.toNat? else none

end RjLLVM.Manifest
