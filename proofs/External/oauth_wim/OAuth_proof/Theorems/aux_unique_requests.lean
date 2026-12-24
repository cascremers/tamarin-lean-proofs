import External.oauth_wim.OAuth_proof.aux_unique_requests
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.aux_unique_requests` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.aux_unique_requests.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.aux_unique_requests.deep :=
  OAuth.aux_unique_requests.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.aux_unique_requests.holds via OAuth.aux_unique_requests.proof
