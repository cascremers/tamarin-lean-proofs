import Distribution.Shared.SharedProofCommands

namespace CardRelayProofCommands
open Lean Elab Command

private def modules : List (String × String) := [
  ("CardRelayNonceOrder.lean",include_str "CardRelayNonceOrder.lean"),
  ("CardRelayState.lean",include_str "CardRelayState.lean"),
  ("CardRelayHistory.lean",include_str "CardRelayHistory.lean"),
  ("CardRelayPhases.lean",include_str "CardRelayPhases.lean")]

def check (name : String) : CommandElabM Unit := do
  for (file,source) in modules do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".CardReplay."))

end CardRelayProofCommands
