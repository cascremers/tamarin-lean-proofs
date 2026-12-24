import External.oauth_wim.OAuth_proof.order
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.order` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.order.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.order.deep :=
  OAuth.order.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.order.holds via OAuth.order.proof
