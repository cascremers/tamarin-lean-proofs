import Shared.Inputs.Dnp3PrintedInputs
import Distribution.Shared.SharedProofCommands

namespace Dnp3PrintedProofCommands
open Lean Elab Command

/-- Recheck a group of shared rule invariants against the imported model.
Both delimiters identify a unique location in the tracked proof source. -/
def declarations (start stop : String) : CommandElabM Unit := do
  let [_, tail] := Dnp3PrintedInputs.symmetric.splitOn start
    | throwError "expected one {start}"
  let [body, _] := tail.splitOn stop
    | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "Dnp3SymmDYProofs.lean" (start ++ body)

end Dnp3PrintedProofCommands
