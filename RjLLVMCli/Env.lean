-- SPDX-License-Identifier: MIT
import Lean.Data.Json
import RjLLVM.Refinement.StrictModel
import RjLLVMCli.StrictText

/-!
# The environment of a certificate

`result.json` records the environment a certificate was checked in (`environment`):

* `toolchain`: the content of `lean-toolchain`;
* `lean_version`: the output of `lean --version` with that toolchain;
* `dependencies`: name, URL and revision of each package of `lake-manifest.json`;
* `lakefile_pins`: name and `rev` of each `[[require]]` of `lakefile.toml`;
* `model`: `RjLLVM.Strict.ModelVersion.current` (the timing table version, its assumptions, the
  environment assumptions, the toolchain and the dependency pins the library was built for).

`rjtv replay --strict` rejects a certificate whose environment differs from the current one
(`envDiffs`); `rjtv revalidate` checks it again in the current environment and records both.
-/

open Lean

namespace RjLLVMCli

def trimS (s : String) : String := s.trimAscii.toString

/-- The packages of `lake-manifest.json`. -/
def manifestDeps (root : System.FilePath) : IO Json := do
  try
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (root / "lake-manifest.json")))
    let pkgs ← IO.ofExcept (j.getObjValAs? (Array Json) "packages")
    let strip (s : String) : String := (s.replace "«" "").replace "»" ""
    return Json.arr <| pkgs.map fun p =>
      let g (k : String) : Json := match p.getObjValAs? String k with
        | .ok s => Json.str s
        | .error _ => Json.null
      let name : Json := match p.getObjValAs? String "name" with
        | .ok s => Json.str (strip s)
        | .error _ => Json.null
      Json.mkObj [("name", name), ("url", g "url"), ("rev", g "rev")]
  catch _ => return Json.null

/-- The value of `key = "value"` on a line of a TOML file, if the line has that form. -/
def tomlStr? (line key : String) : Option String :=
  let l := trimS line
  if l.startsWith key then
    let rest := trimS (l.drop key.length).toString
    if rest.startsWith "=" then
      let v := trimS (rest.drop 1).toString
      if v.startsWith "\"" && v.endsWith "\"" && v.length ≥ 2 then
        some ((v.drop 1).dropEnd 1).toString
      else none
    else none
  else none

/-- The `name` and `rev` of each `[[require]]` of `lakefile.toml`. -/
def lakefilePins (root : System.FilePath) : IO Json := do
  try
    let lines := (← IO.FS.readFile (root / "lakefile.toml")).splitOn "\n"
    let mut out : Array Json := #[]
    let mut inReq := false
    let mut name : Option String := none
    for l in lines do
      let t := trimS l
      if t.startsWith "[" then
        inReq := t == "[[require]]"
        name := none
      else if inReq then
        if let some n := tomlStr? t "name" then name := some n
        if let some r := tomlStr? t "rev" then
          out := out.push (Json.mkObj [("name", match name with
            | some n => Json.str n
            | none => Json.null), ("rev", Json.str r)])
    return Json.arr out
  catch _ => return Json.null

def toolchainJson (root : System.FilePath) : IO Json := do
  try return Json.str (trimS (← IO.FS.readFile (root / "lean-toolchain")))
  catch _ => return Json.null

/-- `ELAN_TOOLCHAIN` set to the toolchain in `root/lean-toolchain`, unless the caller already
set `ELAN_TOOLCHAIN`. Empty when the file is missing. -/
def toolchainEnv (root : System.FilePath) : IO (Array (String × Option String)) := do
  if (← IO.getEnv "ELAN_TOOLCHAIN").isSome then return #[]
  let f := root / "lean-toolchain"
  if !(← f.pathExists) then return #[]
  let tc := trimS (← IO.FS.readFile f)
  return if tc.isEmpty then #[] else #[("ELAN_TOOLCHAIN", some tc)]

/-- The first line of `lean --version` in the repository's environment. -/
def leanVersion (root : System.FilePath) : IO Json := do
  try
    let lake := (← IO.getEnv "RJTV_LAKE").getD "lake"
    let out ← IO.Process.output {
      cmd := lake, args := #["--dir", root.toString, "env", "lean", "--version"],
      env := ← toolchainEnv root }
    if out.exitCode != 0 then return Json.null
    return Json.str (trimS ((out.stdout.splitOn "\n").headD ""))
  catch _ => return Json.null

/-- The current environment (module docstring). -/
def currentEnv (root : System.FilePath) : IO Json := do
  return Json.mkObj [("toolchain", ← toolchainJson root), ("lean_version", ← leanVersion root),
    ("dependencies", ← manifestDeps root), ("lakefile_pins", ← lakefilePins root),
    ("model", modelJson RjLLVM.Strict.ModelVersion.current)]

/-- `name ↦ rev` of an array of objects with `name` and `rev`. -/
def revMap (j : Json) : List (String × String) :=
  match j.getArr? with
  | .ok a => a.toList.filterMap fun p =>
    match p.getObjValAs? String "name", p.getObjValAs? String "rev" with
    | .ok n, .ok r => some (n, r)
    | _, _ => none
  | .error _ => []

/-- The differences between a recorded environment and the current one, one line each. -/
def envDiffs (recorded current : Json) : List String := Id.run do
  let field (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
  let mut out : List String := []
  for k in ["toolchain", "lean_version"] do
    let a := field recorded k
    let b := field current k
    if a.compress != b.compress then
      out := out ++ [s!"{k}: certificate {a.compress}, current {b.compress}"]
  for k in ["dependencies", "lakefile_pins"] do
    let a := revMap (field recorded k)
    let b := revMap (field current k)
    for (n, r) in a do
      match b.lookup n with
      | some r' => if r != r' then out := out ++ [s!"{k} {n}: certificate {r}, current {r'}"]
      | none => out := out ++ [s!"{k} {n}: certificate {r}, absent now"]
    for (n, r) in b do
      if (a.lookup n).isNone then out := out ++ [s!"{k} {n}: absent in the certificate, current {r}"]
    if a.isEmpty && b.isEmpty && (field recorded k).compress != (field current k).compress then
      out := out ++ [s!"{k}: certificate {(field recorded k).compress}, current {(field current k).compress}"]
  let rm := field recorded "model"
  let cm := field current "model"
  for k in ["claim_version", "timing_table", "timing_assumptions", "environment", "toolchain", "deps"] do
    let a := field rm k
    let b := field cm k
    if a.compress != b.compress then
      out := out ++ [s!"model {k}: certificate {a.compress}, current {b.compress}"]
  return out

end RjLLVMCli
