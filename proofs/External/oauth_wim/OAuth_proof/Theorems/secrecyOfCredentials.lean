import External.oauth_wim.OAuth_proof.secrecyOfCredentials
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.secrecyOfCredentials` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.secrecyOfCredentials.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.secrecyOfCredentials.deep :=
  OAuth.secrecyOfCredentials.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.secrecyOfCredentials.holds via OAuth.secrecyOfCredentials.proof
