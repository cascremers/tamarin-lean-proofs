/-! Proof sources for rechecking issuer agreement in each payment model. -/
namespace CardAuthenticationProofInputs

def modules : List (String × String) := [
  ("CardCryptogramRegistration.lean",include_str "CardCryptogramRegistration.lean"),
  ("CardCryptogramMasterKey.lean",include_str "CardCryptogramMasterKey.lean"),
  ("CardCryptogramOrigins.lean",include_str "CardCryptogramOrigins.lean"),
  ("CardCryptogramTransactions.lean",include_str "CardCryptogramTransactions.lean"),
  ("CardIssuerRequestHistory.lean",include_str "CardIssuerRequestHistory.lean"),
  ("CardAgreementOrigins.lean",include_str "CardAgreementOrigins.lean"),
  ("CardIssuerAgreement.lean",include_str "CardIssuerAgreement.lean"),
  ("CardIssuerCommitOrigin.lean",include_str "CardIssuerCommitOrigin.lean"),
  ("CardIssuerInjectivity.lean",include_str "CardIssuerInjectivity.lean")]

end CardAuthenticationProofInputs
