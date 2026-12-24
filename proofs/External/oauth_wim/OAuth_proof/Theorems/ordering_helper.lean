import External.oauth_wim.OAuth_proof.ordering_helper
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.ordering_helper` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.ordering_helper.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.ordering_helper.deep :=
  OAuth.ordering_helper.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.ordering_helper.holds via OAuth.ordering_helper.proof
