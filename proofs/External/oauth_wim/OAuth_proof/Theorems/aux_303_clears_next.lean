import External.oauth_wim.OAuth_proof.aux_303_clears_next
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.aux_303_clears_next` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.aux_303_clears_next.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.aux_303_clears_next.deep :=
  OAuth.aux_303_clears_next.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.aux_303_clears_next.holds via OAuth.aux_303_clears_next.proof
