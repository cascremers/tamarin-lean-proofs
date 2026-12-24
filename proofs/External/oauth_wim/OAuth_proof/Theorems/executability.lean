import External.oauth_wim.OAuth_proof.executability
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.executability` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.executability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.executability.deep :=
  OAuth.executability.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.executability.holds via OAuth.executability.proof
