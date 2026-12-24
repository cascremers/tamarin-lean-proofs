import Lean

/-! Recheck the same inputs and derivations under this export's own rules. -/
open Lean Elab Command in
elab "#replay_GjmA1b1SanityA4B3" : command => do
  let src := include_str "../../Distribution/examples/sapic/manual_proofs/fairexchange_gjm/GJMLocks_a1b1/GjmA1b1SanityA4B3Proofs.lean"
  let steps := (src.splitOn "\n").dropWhile (fun l => !l.startsWith "def s0 ")
  for line in steps.takeWhile (fun l => !l.startsWith "#tamarin_model_correspondence") do
    if line.isEmpty then continue
    unless line.startsWith "def " || line.startsWith "theorem " do
      throwError "unexpected certificate line"
    match Parser.runParserCategory (← getEnv) `command line "<transaction>" with
    | .error msg => throwError "cannot parse step: {msg}"
    | .ok stx => elabCommand stx
