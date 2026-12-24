import Distribution.examples.regression.trace.soundness_sapic_state_delete.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_delete.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateDelete.control_deleted_unreachable` of `examples/regression/trace/soundness-sapic-state-delete.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_delete.control_deleted_unreachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateDelete.deep _root_.SoundnessSapicStateDelete.control_deleted_unreachable.deep :=
  SoundnessSapicStateDelete.control_deleted_unreachable.semantics_iff.2 SoundnessSapicStateDelete.control_deleted_unreachable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_delete.control_deleted_unreachable.holds via SoundnessSapicStateDelete.control_deleted_unreachable_proof
