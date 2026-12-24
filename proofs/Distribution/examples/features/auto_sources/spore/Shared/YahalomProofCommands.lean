import Shared.Inputs.YahalomProofInputs
import Distribution.Shared.SharedProofCommands

namespace YahalomProofCommands
open Lean Elab Command

/-- Check the indicated sequence of declarations against the importing variant. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_, tail] := YahalomProofInputs.proof.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "YahalomSessionKeyProofs.lean" (start ++ body)

end YahalomProofCommands
