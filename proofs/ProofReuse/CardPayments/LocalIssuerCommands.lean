import ProofReuse.CardPayments.LocalAgreementCommands

namespace CardLocalIssuerProofCommands
open Lean Elab Command

def check (name : String) : CommandElabM Unit := do
  for (file,source) in [("CardIssuerInjectivity.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardIssuerInjectivity.lean"),
      ("CardLocalIssuerHistory.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalIssuerHistory.lean"),
      ("CardLocalAuthorities.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalAuthorities.lean"),
      ("CardLocalIssuerAgreement.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalIssuerAgreement.lean")] do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".LocalPayment."))

end CardLocalIssuerProofCommands
