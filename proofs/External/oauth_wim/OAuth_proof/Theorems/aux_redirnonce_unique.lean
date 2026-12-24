import External.oauth_wim.OAuth_proof.aux_redirnonce_unique
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.aux_redirnonce_unique` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.aux_redirnonce_unique.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.aux_redirnonce_unique.deep :=
  OAuth.aux_redirnonce_unique.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.aux_redirnonce_unique.holds via OAuth.aux_redirnonce_unique.proof
