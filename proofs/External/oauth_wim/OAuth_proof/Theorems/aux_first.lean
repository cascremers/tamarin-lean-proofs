import External.oauth_wim.OAuth_proof.aux_first
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.aux_first` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.aux_first.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.aux_first.deep :=
  OAuth.aux_first.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.aux_first.holds via OAuth.aux_first.proof
