import External.double_ratchet_clone_detection.double_ratchet.step_must_be_preceded_by_associate
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `double_ratchet.step_must_be_preceded_by_associate` of `corpus-large/double-ratchet-clone-detection/double_ratchet.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.step_must_be_preceded_by_associate.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.double_ratchet.deep _root_.double_ratchet.step_must_be_preceded_by_associate.deep :=
  double_ratchet.step_must_be_preceded_by_associate.proof
#semantics_holds_axioms TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.step_must_be_preceded_by_associate.holds via double_ratchet.step_must_be_preceded_by_associate.proof
