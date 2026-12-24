import Lean

/-! Recheck the GJMLocks_a1b1 fullfairnessB refutation trace under another export's own rules. -/
open Lean Elab Command in
elab "#replay_GjmA1b1FullfairnessBSteps" : command => do
  let src := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/GJMLocks_a1b1/GjmA1b1FullfairnessBProofs.lean"
  let steps := (src.splitOn "\n").dropWhile (fun l => !l.startsWith "def s0 ")
  for line in steps.takeWhile (fun l => !l.startsWith "#tamarin_model_correspondence") do
    if line.isEmpty then continue
    unless line.startsWith "def " || line.startsWith "theorem " do
      throwError "unexpected certificate line"
    match Parser.runParserCategory (← getEnv) `command line "<transaction>" with
    | .error msg => throwError "cannot parse step: {msg}"
    | .ok stx => elabCommand stx
