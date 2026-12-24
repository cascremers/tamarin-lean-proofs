import ProofReuse.Commands
import TamarinDyLean.ProtocolProofs.LinearStages

namespace CardTerminalProofCommands
open Lean Elab Command

private def modules : List (String × String) := [
  ("CardTerminalResponseHistory.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Terminal/CardTerminalResponseHistory.lean"),
  ("CardTerminalAgreement.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Terminal/CardTerminalAgreement.lean"),
  ("CardOfflinePINRestriction.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Authentication/CardOfflinePINRestriction.lean"),
  ("CardTerminalCommitOrigin.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Terminal/CardTerminalCommitOrigin.lean"),
  ("CardTerminalInjectivity.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Terminal/CardTerminalInjectivity.lean")]

/-- Extend the issuer proof for the same model with the return-channel
and terminal-side obligations. -/
def check (name : String) : CommandElabM Unit := do
  for (file,source) in modules do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".CardReplay."))

end CardTerminalProofCommands
