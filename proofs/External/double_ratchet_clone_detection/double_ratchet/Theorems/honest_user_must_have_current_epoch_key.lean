import External.double_ratchet_clone_detection.double_ratchet.honest_user_must_have_current_epoch_key
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `double_ratchet.honest_user_must_have_current_epoch_key` of `corpus-large/double-ratchet-clone-detection/double_ratchet.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.honest_user_must_have_current_epoch_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.double_ratchet.deep _root_.double_ratchet.honest_user_must_have_current_epoch_key.deep :=
  double_ratchet.honest_user_must_have_current_epoch_key.proof
#semantics_holds_axioms TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.honest_user_must_have_current_epoch_key.holds via double_ratchet.honest_user_must_have_current_epoch_key.proof
