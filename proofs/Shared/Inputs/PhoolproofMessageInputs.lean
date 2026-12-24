import Distribution.Shared.SharedProofCommands

namespace PhoolproofMessageInputs
open Lean Elab Command

def theoryText := include_str "../../Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_MA/ReplayModel.lean"
private def eaProof := include_str "../../Distribution/examples/thesis_LaraSchmid_evoting/chapter5_HumanErrors/AuthenticationProtocols/Phoolproof_EA/Proofs.lean"

/-- Recheck the common key, channel and human rules from the entity-authentication model. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_, tail] := eaProof.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "PhoolproofEAProofs.lean" (start ++ body)

end PhoolproofMessageInputs
