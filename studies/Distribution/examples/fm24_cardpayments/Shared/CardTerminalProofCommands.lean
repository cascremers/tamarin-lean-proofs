import Distribution.Shared.SharedProofCommands
import TamarinDyLean.ProtocolProofs.LinearStages

namespace CardTerminalProofCommands
open Lean Elab Command

private def modules : List (String × String) := [
  ("CardTerminalResponseHistory.lean",include_str "CardTerminalResponseHistory.lean"),
  ("CardTerminalAgreement.lean",include_str "CardTerminalAgreement.lean"),
  ("CardOfflinePINRestriction.lean",include_str "CardOfflinePINRestriction.lean"),
  ("CardTerminalCommitOrigin.lean",include_str "CardTerminalCommitOrigin.lean"),
  ("CardTerminalInjectivity.lean",include_str "CardTerminalInjectivity.lean")]

/-- Extend the issuer proof for the same model with the return-channel
and terminal-side obligations. -/
def check (name : String) : CommandElabM Unit := do
  for (file,source) in modules do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".CardReplay."))

end CardTerminalProofCommands
