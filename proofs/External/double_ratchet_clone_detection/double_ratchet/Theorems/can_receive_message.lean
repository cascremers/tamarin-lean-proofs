import External.double_ratchet_clone_detection.double_ratchet.can_receive_message
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `double_ratchet.can_receive_message` of `corpus-large/double-ratchet-clone-detection/double_ratchet.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.can_receive_message.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.double_ratchet.deep _root_.double_ratchet.can_receive_message.deep :=
  double_ratchet.can_receive_message.proof
#semantics_holds_axioms TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.can_receive_message.holds via double_ratchet.can_receive_message.proof
