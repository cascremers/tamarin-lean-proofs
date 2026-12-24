/-! Proof declarations checked against each online-authorized C8 model. -/
namespace CardIssuerProofInputs

def terms : String := include_str "../../Distribution/examples/fm24_cardpayments/Shared/Issuer/CardOnlineIssuerTerms.lean"
def authorization : String := include_str "../../Distribution/examples/fm24_cardpayments/Shared/Issuer/CardOnlineIssuerAuthorization.lean"
def flow : String := include_str "../../Distribution/examples/fm24_cardpayments/Shared/Issuer/CardOnlineIssuerFlow.lean"

end CardIssuerProofInputs
