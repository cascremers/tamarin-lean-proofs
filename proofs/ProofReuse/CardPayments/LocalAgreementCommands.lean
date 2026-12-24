import ProofReuse.CardPayments.LocalCommands

namespace CardLocalAgreementProofCommands
open Lean Elab Command

def check (name : String) : CommandElabM Unit := do
  for (file,source) in [("CardAgreementOrigins.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardAgreementOrigins.lean"),
      ("CardTerminalResponseHistory.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardTerminalResponseHistory.lean"),
      ("CardLocalTerminalLinearity.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalTerminalLinearity.lean"),
      ("CardLocalTerminalOrigin.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalTerminalOrigin.lean"),
      ("CardLocalAgreement.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalAgreement.lean")] do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".LocalPayment."))

end CardLocalAgreementProofCommands
