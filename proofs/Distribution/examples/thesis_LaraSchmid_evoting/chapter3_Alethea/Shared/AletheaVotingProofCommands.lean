import Shared.Inputs.AletheaVotingProofInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.Replay.Semantics

namespace AletheaVotingProofCommands
open Lean Elab Command

/-- Recheck the two-voter transcript in the source theory's functional variant. -/
def check (base : String) : CommandElabM Unit := do
  let source := if base == "aletheaD_vot_SmHh" then AletheaVotingProofInputs.delegated else AletheaVotingProofInputs.standard
  let target := base ++ "_functional"
  SharedProofCommands.check (base ++ ".lean")
    ((source.replace base target).replace "theorem functional_proof" "theorem checked_functional")

end AletheaVotingProofCommands
