import External.oauth_wim.OAuth_proof.single_iter_body
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.single_iter_body` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.single_iter_body.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.single_iter_body.deep :=
  OAuth.single_iter_body.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.single_iter_body.holds via OAuth.single_iter_body.proof
