/-! Proof sources for rechecking issuer agreement in each payment model. -/
namespace CardAuthenticationProofInputs

def modules : List (String × String) := [
  ("CardCryptogramRegistration.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Cryptograms/CardCryptogramRegistration.lean"),
  ("CardCryptogramMasterKey.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Cryptograms/CardCryptogramMasterKey.lean"),
  ("CardCryptogramOrigins.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Cryptograms/CardCryptogramOrigins.lean"),
  ("CardCryptogramTransactions.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Cryptograms/CardCryptogramTransactions.lean"),
  ("CardIssuerRequestHistory.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Issuer/CardIssuerRequestHistory.lean"),
  ("CardAgreementOrigins.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Authentication/CardAgreementOrigins.lean"),
  ("CardIssuerAgreement.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Issuer/CardIssuerAgreement.lean"),
  ("CardIssuerCommitOrigin.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Issuer/CardIssuerCommitOrigin.lean"),
  ("CardIssuerInjectivity.lean",include_str "../../Distribution/examples/fm24_cardpayments/Shared/Issuer/CardIssuerInjectivity.lean")]

end CardAuthenticationProofInputs
