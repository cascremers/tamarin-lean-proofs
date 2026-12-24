import Shared.Inputs.AletheaBallotInputs
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.Shared.AletheaEligibilityProofCommands

namespace AletheaBallotProofCommands
open Lean Elab Command

inductive Source where
  | honest
  | server

/-- Recheck the channel and device proofs in the ballot model that uses them. -/
def reuse (model : String) (which : Source) (start stop : String) : CommandElabM Unit := do
  let text := match which with
    | .honest => AletheaEligibilityInputs.honest
    | .server => AletheaEligibilityInputs.modeledServer
  let body ← AletheaEligibilityProofCommands.fragment text start stop
  SharedProofCommands.check "AletheaBallotOrigin.lean"
    (body.replace "namespace aletheaD_vot_ShHh\n" ("namespace " ++ model ++ ".BallotOrigin\n"))

/-- The printed functional model flattens the server's tuples in these two rules. -/
def modelRule (model start next : String) : CommandElabM Unit := do
  if model.endsWith "_functional" then
    let [_, tail] := AletheaBallotInputs.functionalSetup.splitOn ("\n" ++ start ++ " :") |
      throwError "missing unique declaration {start}"
    let body := (tail.splitOn "\nrun_cmd").head!
    SharedProofCommands.check "AletheaFunctionalRule.lean" (start ++ " :" ++ body)
  else
    reuse model .server start next

def functional : CommandElabM Unit := do
  let body := (AletheaBallotInputs.ballotProof.replace "aletheaD_vot_SmHh" "aletheaD_vot_SmHh_functional").replace
    "theorem ballotsFromVoters_proof" "theorem checked_ballotsFromVoters"
  SharedProofCommands.check "AletheaDVotingBallotOriginProofs.lean" body

end AletheaBallotProofCommands
