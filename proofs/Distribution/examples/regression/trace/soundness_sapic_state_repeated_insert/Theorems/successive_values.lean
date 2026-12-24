import Distribution.examples.regression.trace.soundness_sapic_state_repeated_insert.Replay.successive_values
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateRepeatedInsert.successive_values` of `examples/regression/trace/soundness-sapic-state-repeated-insert.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_repeated_insert.successive_values.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateRepeatedInsert.deep _root_.SoundnessSapicStateRepeatedInsert.successive_values.deep :=
  SoundnessSapicStateRepeatedInsert.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_repeated_insert.successive_values.holds via SoundnessSapicStateRepeatedInsert.Replay.proof
