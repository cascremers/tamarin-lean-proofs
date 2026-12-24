import Shared.Inputs.AletheaEligibilityInputs
import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

namespace AletheaEligibilityProofCommands
open Lean Elab Command

/-- Retrieve a uniquely delimited group of declarations from a tracked Lean source. -/
def fragment (source start stop : String) : CommandElabM String := do
  let [_, tail] := source.splitOn start | throwError "expected one {start}"
  let [body, _] := tail.splitOn stop | throwError "expected one {stop} after {start}"
  return start ++ body

/-- Recheck the selected declarations of the archived proof in the functional model.
The two inputs are Lake dependencies. Each delimiter must occur exactly once. -/
def declarations (honest : Bool) (start stop : String) : CommandElabM Unit := do
  let (model, source) := if honest then ("ShHh", AletheaEligibilityInputs.honest)
                         else ("SmHh", AletheaEligibilityInputs.modeledServer)
  let body ← fragment source start stop
  let base := "aletheaD_vot_" ++ model
  SharedProofCommands.check ("ThAletheaDVot" ++ model ++ "EligProofs.lean")
    (body.replace ("namespace " ++ base ++ "\n") ("namespace " ++ base ++ "_functional.FunctionalEligibility\n"))

end AletheaEligibilityProofCommands
