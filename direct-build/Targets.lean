import Lean.Elab.Import
import Lake.Load.Workspace
import Lake

/- List indexed theorems whose entire import closure is available in this
   project. Run in direct-build/ after setup. Compiling those theorems remains the
   test for elaborator, tactic and other non-import dependencies. -/
open Lean System

private def fileFor (pkg : Lake.Package) (moduleName : Name) : Option FilePath := do
  let base ← match moduleName.getRoot.toString with
    | "Distribution" | "External" => some "../proofs"
    | "ProofReuse" => do
      guard (pkg.findModule? moduleName).isSome
      some "../proofs"
    | "TamarinDyLean" => some "../.method/tamarindylean"
    | _ => none
  let path := moduleName.toString.replace "«" "" |>.replace "»" "" |>.replace "." "/"
  return FilePath.mk base / (path ++ ".lean")

private partial def available (pkg : Lake.Package) (cache : IO.Ref (Std.HashMap Name Bool)) (mod : Name) : IO Bool := do
  if let some ok := (← cache.get)[mod]? then return ok
  if ["Init", "Lean", "Std", "Tamarin", "TamarinShared", "TamarinCertCore"].contains mod.getRoot.toString then
    return true
  let some file := fileFor pkg mod | return false
  let (imports, _, messages) ← Lean.Elab.parseImports (← IO.FS.readFile file) (some file.toString)
  if messages.hasErrors then throw (IO.userError s!"cannot parse imports in {file}")
  let ok ← imports.allM fun dep => available pkg cache dep.module
  cache.modify (·.insert mod ok)
  return ok

def main : IO Unit := do
  -- Only consider reuse helpers registered in this package, with their file inputs.
  let (elan, some lean, some lake) ← Lake.findInstall? | throw (IO.userError "missing Lean or Lake")
  let .ok env ← (Lake.Env.compute lake lean elan).toBaseIO | throw (IO.userError "missing Lake environment")
  let some ws ← (Lake.loadWorkspaceRoot {lakeEnv := env, wsDir := ← IO.currentDir}).toBaseIO
    | throw (IO.userError "cannot load direct package")
  let pkg := ws.root
  let cache ← IO.mkRef ({} : Std.HashMap Name Bool)
  let rows ← IO.FS.lines "../proofs/index.tsv"
  let some col := (rows[0]!.splitOn "\t").findIdx? (· == "proof")
    | throw (IO.userError "missing proof column in index")
  for row in rows[1:] do
    let proof := (row.splitOn "\t")[col]!
    let name := ((proof.dropPrefix "proofs/").dropSuffix ".lean").toString.replace "/" "."
    if ← available pkg cache name.toName then IO.println s!"+{name}:olean"
