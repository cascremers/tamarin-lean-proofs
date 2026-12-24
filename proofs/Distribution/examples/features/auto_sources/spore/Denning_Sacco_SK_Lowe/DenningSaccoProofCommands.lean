import Shared.Inputs.DenningSaccoLoweInputs
import Distribution.Shared.SharedProofCommands

namespace DenningSaccoProofCommands
open Lean Elab Command

/-- Elaborate the shared server, ticket, and confidentiality arguments against
the rules and message algebra of the importing model. -/
def reuse (start stop : String) : CommandElabM Unit := do
  let [_, tail] := DenningSaccoLoweInputs.proof.splitOn start | throwError "expected one {start}"
  let [body, _] := tail.splitOn stop | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "DenningSaccoTicketInvariant.lean" (start ++ body)

end DenningSaccoProofCommands
