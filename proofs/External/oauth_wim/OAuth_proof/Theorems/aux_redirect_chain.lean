import External.oauth_wim.OAuth_proof.aux_redirect_chain
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.aux_redirect_chain` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.aux_redirect_chain.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.aux_redirect_chain.deep :=
  OAuth.aux_redirect_chain.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.aux_redirect_chain.holds via OAuth.aux_redirect_chain.proof
