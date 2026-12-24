/-! Proof declarations checked against each online-authorized C8 model. -/
namespace CardIssuerProofInputs

def terms : String := include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardOnlineIssuerTerms.lean"
def authorization : String := include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardOnlineIssuerAuthorization.lean"
def flow : String := include_str "../../Distribution/examples/fm24_cardpayments/Shared/CardOnlineIssuerFlow.lean"

end CardIssuerProofInputs
