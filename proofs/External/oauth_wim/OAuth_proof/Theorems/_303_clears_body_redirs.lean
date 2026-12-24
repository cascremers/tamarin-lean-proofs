import External.oauth_wim.OAuth_proof._303_clears_body_redirs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.303_clears_body_redirs` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof._303_clears_body_redirs.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.«303_clears_body_redirs».deep :=
  OAuth.«303_clears_body_redirs».proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof._303_clears_body_redirs.holds via OAuth.«303_clears_body_redirs».proof
