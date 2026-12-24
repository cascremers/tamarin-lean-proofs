import External.oauth_wim.OAuth_proof.uniqueness_in_first_msg_nonce
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OAuth.uniqueness_in_first_msg_nonce` of `corpus-large/oauth-wim/OAuth_proof.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.oauth_wim.OAuth_proof.uniqueness_in_first_msg_nonce.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OAuth.deep _root_.OAuth.uniqueness_in_first_msg_nonce.deep :=
  OAuth.uniqueness_in_first_msg_nonce.proof
#semantics_holds_axioms TamarinProofs.Large.oauth_wim.OAuth_proof.uniqueness_in_first_msg_nonce.holds via OAuth.uniqueness_in_first_msg_nonce.proof
