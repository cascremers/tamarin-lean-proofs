import Distribution.examples.regression.trace.soundness_sapic_state_supported.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_supported.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateSupported.updated_value` of `examples/regression/trace/soundness-sapic-state-supported.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_supported.updated_value.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateSupported.deep _root_.SoundnessSapicStateSupported.updated_value.deep :=
  SoundnessSapicStateSupported.updated_value.semantics_iff.2 SoundnessSapicStateSupported.updated_value_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_supported.updated_value.holds via SoundnessSapicStateSupported.updated_value_proof
