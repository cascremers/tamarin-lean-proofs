import Distribution.examples.fm24_cardpayments.Shared.CardLocalProofCommands

namespace CardLocalAgreementProofCommands
open Lean Elab Command

def check (name : String) : CommandElabM Unit := do
  for (file,source) in [("CardAgreementOrigins.lean",include_str "CardAgreementOrigins.lean"),
      ("CardTerminalResponseHistory.lean",include_str "CardTerminalResponseHistory.lean"),
      ("CardLocalTerminalLinearity.lean",include_str "CardLocalTerminalLinearity.lean"),
      ("CardLocalTerminalOrigin.lean",include_str "CardLocalTerminalOrigin.lean"),
      ("CardLocalAgreement.lean",include_str "CardLocalAgreement.lean")] do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".LocalPayment."))

end CardLocalAgreementProofCommands
