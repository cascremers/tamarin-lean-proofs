import Distribution.examples.regression.trace.soundness_sapic_state_supported.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_supported.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateSupported.initial_value` of `examples/regression/trace/soundness-sapic-state-supported.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_supported.initial_value.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateSupported.deep _root_.SoundnessSapicStateSupported.initial_value.deep :=
  SoundnessSapicStateSupported.initial_value.semantics_iff.2 SoundnessSapicStateSupported.initial_value_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_supported.initial_value.holds via SoundnessSapicStateSupported.initial_value_proof
