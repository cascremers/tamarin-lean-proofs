import External.oauth_wim.OAuth_proof.aux_honest_replies
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.aux_honest_replies` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.aux_honest_replies.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.aux_honest_replies.deep :=
  OAuth.aux_honest_replies.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.aux_honest_replies.holds via OAuth.aux_honest_replies.proof
