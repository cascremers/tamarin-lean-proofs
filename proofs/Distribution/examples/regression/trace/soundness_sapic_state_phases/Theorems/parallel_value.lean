import Distribution.examples.regression.trace.soundness_sapic_state_phases.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_phases.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStatePhases.parallel_value` of `examples/regression/trace/soundness-sapic-state-phases.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.parallel_value.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStatePhases.deep _root_.SoundnessSapicStatePhases.parallel_value.deep :=
  SoundnessSapicStatePhases.parallel_value.semantics_iff.2 SoundnessSapicStatePhases.parallel_value_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.parallel_value.holds via SoundnessSapicStatePhases.parallel_value_proof
