import Distribution.examples.fm24_cardpayments.Shared.CardAuthenticationProofCommands
import TamarinDyLean.ProtocolProofs.VerifiedSignature
import TamarinDyLean.ProtocolProofs.SignatureExecution
import TamarinDyLean.ProtocolProofs.AllocationConclusion

namespace CardLocalProofCommands
open Lean Elab Command

private def modules : List (String × String) := [
  ("CardLocalCredentials.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalCredentials.lean"),
  ("CardCertificateOrigins.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardCertificateOrigins.lean"),
  ("CardLocalCertificates.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalCertificates.lean"),
  ("CardLocalPointModel.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalPointModel.lean"),
  ("CardLocalPointFlow.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalPointFlow.lean"),
  ("CardLocalKeyProtection.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalKeyProtection.lean"),
  ("CardLocalSessionKey.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalSessionKey.lean"),
  ("CardLocalTerminalKey.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalTerminalKey.lean"),
  ("CardLocalResponseFields.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalResponseFields.lean"),
  ("CardLocalResponseOrigin.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalResponseOrigin.lean"),
  ("CardLocalReceipt.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalReceipt.lean"),
  ("CardLocalPayment.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalPayment.lean"),
  ("CardLocalApproval.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardLocalApproval.lean")]

/-- Independently check the local authentication argument against this source
theory's actual rules, equational theory, and online or offline acceptance rule. -/
def check (name : String) : CommandElabM Unit := do
  let base := [("CardOnlineIssuerTerms.lean",CardIssuerProofInputs.terms),
    ("CardOnlineIssuerAuthorization.lean",CardIssuerProofInputs.authorization)]
  for (file,source) in base ++ CardAuthenticationProofInputs.modules.take 5 ++ modules do
    SharedProofCommands.check file (source.replace "C8_LocalAuth_CopyIAD_NoCVM_Low." (name ++ ".LocalPayment."))

end CardLocalProofCommands
