import ProofReuse.CardPayments.LocalCommands

namespace CardLocalAgreementProofCommands
open Lean Elab Command

def check (name : String) : CommandElabM Unit := do
  for (file,source) in [("CardAgreementOrigins.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Authentication/CardAgreementOrigins.lean"),
      ("CardTerminalResponseHistory.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Terminal/CardTerminalResponseHistory.lean"),
      ("CardLocalTerminalLinearity.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Terminal/CardLocalTerminalLinearity.lean"),
      ("CardLocalTerminalOrigin.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Terminal/CardLocalTerminalOrigin.lean"),
      ("CardLocalAgreement.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Authentication/CardLocalAgreement.lean")] do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".LocalPayment."))

end CardLocalAgreementProofCommands
