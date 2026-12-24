import External.double_ratchet_clone_detection.double_ratchet.sound_clone_detection
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `double_ratchet.sound_clone_detection` of `corpus-large/double-ratchet-clone-detection/double_ratchet.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.sound_clone_detection.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.double_ratchet.deep _root_.double_ratchet.sound_clone_detection.deep :=
  double_ratchet.sound_clone_detection.proof
#semantics_holds_axioms TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.sound_clone_detection.holds via double_ratchet.sound_clone_detection.proof
