/-! Proof declarations checked against each online-authorized C8 model. -/
namespace CardIssuerProofInputs

def terms : String := include_str "../../TamarinTestsTrace/CardOnlineIssuerTerms.lean"
def authorization : String := include_str "../../TamarinTestsTrace/CardOnlineIssuerAuthorization.lean"
def flow : String := include_str "../../TamarinTestsTrace/CardOnlineIssuerFlow.lean"

end CardIssuerProofInputs
