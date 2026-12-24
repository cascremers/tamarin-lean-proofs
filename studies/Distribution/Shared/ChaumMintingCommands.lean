import Shared.Inputs.ChaumMintingInputs
import Distribution.Shared.SharedProofCommands
namespace ChaumMintingCommands
open Lean Elab Command

def model (source name : String) : CommandElabM Unit := do
  let [_, tail] := source.splitOn "\ntheory Chaum_Offline_Anonymity" | throwError "expected the Chaum theory"
  let [body, _] := tail.splitOn "#end_spthy" | throwError "expected the end of the source theory"
  SharedProofCommands.check "chaum_offline_anonymity.lean" ("theory " ++ name ++ body ++ "#end_spthy")

/-- Recheck precisely the declarations between the two markers in the archived proof. -/
def declarations (name start stop : String) : CommandElabM Unit := do
  let [_, tail] := ChaumMintingInputs.mintingProof.splitOn start | throwError "expected one {start}"
  let [body, _] := tail.splitOn stop | throwError "expected one {stop} after {start}"
  SharedProofCommands.check "ConvChaumOfflineProofs.lean" ((start ++ body).replace "Chaum_Offline_Anonymity" name)

end ChaumMintingCommands
