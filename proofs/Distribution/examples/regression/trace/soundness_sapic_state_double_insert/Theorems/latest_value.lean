import Distribution.examples.regression.trace.soundness_sapic_state_double_insert.Proofs
import Distribution.examples.regression.trace.soundness_sapic_state_double_insert.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateDoubleInsert.latest_value` of `examples/regression/trace/soundness-sapic-state-double-insert.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_double_insert.latest_value.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateDoubleInsert.deep _root_.SoundnessSapicStateDoubleInsert.latest_value.deep :=
  SoundnessSapicStateDoubleInsert.latest_value.semantics_iff.2 SoundnessSapicStateDoubleInsert.latest_value_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_double_insert.latest_value.holds via SoundnessSapicStateDoubleInsert.latest_value_proof
