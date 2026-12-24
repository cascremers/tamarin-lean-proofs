import External.oauth_wim.OAuth_proof.linearize
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.linearize` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.linearize.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.linearize.deep :=
  OAuth.linearize.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.linearize.holds via OAuth.linearize.proof
