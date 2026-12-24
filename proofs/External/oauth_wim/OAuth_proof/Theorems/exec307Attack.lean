import External.oauth_wim.OAuth_proof.exec307Attack
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.exec307Attack` of `corpus-large/oauth-wim/OAuth_proof.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.exec307Attack.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.exec307Attack.deep :=
  OAuth.exec307Attack.refutation
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.exec307Attack.fails via OAuth.exec307Attack.refutation
