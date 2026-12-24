import Distribution.examples.regression.trace.soundness_sapic_state_phases.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_phases.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStatePhases.stopped_value` of `examples/regression/trace/soundness-sapic-state-phases.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.stopped_value.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStatePhases.deep _root_.SoundnessSapicStatePhases.stopped_value.deep :=
  SoundnessSapicStatePhases.stopped_value.semantics_iff.2 SoundnessSapicStatePhases.stopped_value_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.stopped_value.holds via SoundnessSapicStatePhases.stopped_value_proof
