import Distribution.examples.regression.trace.soundness_sapic_state_overwrite.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_overwrite.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateOverwrite.latest_value` of `examples/regression/trace/soundness-sapic-state-overwrite.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_overwrite.latest_value.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateOverwrite.deep _root_.SoundnessSapicStateOverwrite.latest_value.deep :=
  SoundnessSapicStateOverwrite.latest_value.semantics_iff.2 SoundnessSapicStateOverwrite.latest_value_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_overwrite.latest_value.holds via SoundnessSapicStateOverwrite.latest_value_proof
