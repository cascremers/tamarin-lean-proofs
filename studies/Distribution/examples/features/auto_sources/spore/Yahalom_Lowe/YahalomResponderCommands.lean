import Shared.Inputs.YahalomResponderInputs
import Distribution.Shared.SharedProofCommands

namespace YahalomResponderCommands
open Lean Elab Command

/-- Recheck a sequence of proof declarations using the importing model's rules. -/
def reuse (source file start stop : String) : CommandElabM Unit := do
  let [_, tail] := source.splitOn ("\n" ++ start) | throwError "expected one {start}"
  let [body, _] := tail.splitOn ("\n" ++ stop) | throwError "expected one {stop} after {start}"
  SharedProofCommands.check file (start ++ body)

end YahalomResponderCommands
