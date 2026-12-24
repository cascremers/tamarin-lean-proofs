import External.double_ratchet_clone_detection.double_ratchet.non_zero_rcv_nr_must_have_been_received
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `double_ratchet.non_zero_rcv_nr_must_have_been_received` of `corpus-large/double-ratchet-clone-detection/double_ratchet.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.non_zero_rcv_nr_must_have_been_received.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.double_ratchet.deep _root_.double_ratchet.non_zero_rcv_nr_must_have_been_received.deep :=
  double_ratchet.non_zero_rcv_nr_must_have_been_received.proof
#semantics_holds_axioms TamarinProofs.Large.double_ratchet_clone_detection.double_ratchet.non_zero_rcv_nr_must_have_been_received.holds via double_ratchet.non_zero_rcv_nr_must_have_been_received.proof
