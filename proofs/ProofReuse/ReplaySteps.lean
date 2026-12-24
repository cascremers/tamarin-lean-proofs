import Lean

/-! Recheck a sequence of protocol inputs and derivations under a new theory.
Only the step declarations are shared. Each importer must establish the model
correspondence, restrictions and formula in its own namespace. -/

namespace ReplaySteps
open Lean Elab Command

def elaborate (src : String) : CommandElabM Unit := do
  let steps := (src.splitOn "\n").dropWhile (fun l => !l.startsWith "def s0 ")
  for line in steps.takeWhile (fun l => !l.startsWith "#tamarin_model_correspondence" && !l.startsWith "#eval") do
    if line.isEmpty then continue
    unless line.startsWith "def " || line.startsWith "theorem " do
      throwError "unexpected certificate line"
    match Parser.runParserCategory (← getEnv) `command line "<replay-steps>" with
    | .error msg => throwError "cannot parse step: {msg}"
    | .ok stx => elabCommand stx

end ReplaySteps
