import Distribution.examples.fm24_cardpayments.Shared.CardLocalAgreementProofCommands

namespace CardLocalIssuerProofCommands
open Lean Elab Command

def check (name : String) : CommandElabM Unit := do
  for (file,source) in [("CardIssuerInjectivity.lean",include_str "CardIssuerInjectivity.lean"),
      ("CardLocalIssuerHistory.lean",include_str "CardLocalIssuerHistory.lean"),
      ("CardLocalAuthorities.lean",include_str "CardLocalAuthorities.lean"),
      ("CardLocalIssuerAgreement.lean",include_str "CardLocalIssuerAgreement.lean")] do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".LocalPayment."))

end CardLocalIssuerProofCommands
