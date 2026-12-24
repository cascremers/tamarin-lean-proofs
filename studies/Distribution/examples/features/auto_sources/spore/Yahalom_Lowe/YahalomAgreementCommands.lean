import Shared.Inputs.YahalomAgreementInputs
import Distribution.Shared.SharedProofCommands

namespace YahalomAgreementCommands
open Lean Elab Command

/-- Check the indicated sequence of declarations against the importing variant. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_, tail] := YahalomAgreementInputs.proof.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "YahalomInitiatorAgreementProofs.lean" (start ++ body)

end YahalomAgreementCommands
