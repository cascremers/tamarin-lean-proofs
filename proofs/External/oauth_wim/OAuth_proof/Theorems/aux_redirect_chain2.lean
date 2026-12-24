import External.oauth_wim.OAuth_proof.aux_redirect_chain2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.aux_redirect_chain2` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.aux_redirect_chain2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.aux_redirect_chain2.deep :=
  OAuth.aux_redirect_chain2.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.aux_redirect_chain2.holds via OAuth.aux_redirect_chain2.proof
