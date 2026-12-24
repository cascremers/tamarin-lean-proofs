import External.double_ratchet_clone_detection.double_ratchet.sound_clone_detection_message_number
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `double_ratchet.sound_clone_detection_message_number` of `corpus-large/double-ratchet-clone-detection/double_ratchet.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.sound_clone_detection_message_number.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.double_ratchet.deep _root_.double_ratchet.sound_clone_detection_message_number.deep :=
  double_ratchet.sound_clone_detection_message_number.proof
#semantics_holds_axioms TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.sound_clone_detection_message_number.holds via double_ratchet.sound_clone_detection_message_number.proof
