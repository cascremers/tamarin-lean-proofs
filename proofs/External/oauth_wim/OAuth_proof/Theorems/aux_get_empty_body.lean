import External.oauth_wim.OAuth_proof.aux_get_empty_body
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.aux_get_empty_body` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.aux_get_empty_body.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.aux_get_empty_body.deep :=
  OAuth.aux_get_empty_body.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.aux_get_empty_body.holds via OAuth.aux_get_empty_body.proof
