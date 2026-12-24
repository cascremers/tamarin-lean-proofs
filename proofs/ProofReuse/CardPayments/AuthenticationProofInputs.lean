/-! Proof sources for rechecking issuer agreement in each payment model. -/
namespace CardAuthenticationProofInputs

def modules : List (String × String) := [
  ("CardCryptogramRegistration.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardCryptogramRegistration.lean"),
  ("CardCryptogramMasterKey.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardCryptogramMasterKey.lean"),
  ("CardCryptogramOrigins.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardCryptogramOrigins.lean"),
  ("CardCryptogramTransactions.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardCryptogramTransactions.lean"),
  ("CardIssuerRequestHistory.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardIssuerRequestHistory.lean"),
  ("CardAgreementOrigins.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardAgreementOrigins.lean"),
  ("CardIssuerAgreement.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardIssuerAgreement.lean"),
  ("CardIssuerCommitOrigin.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardIssuerCommitOrigin.lean"),
  ("CardIssuerInjectivity.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardIssuerInjectivity.lean")]

end CardAuthenticationProofInputs
