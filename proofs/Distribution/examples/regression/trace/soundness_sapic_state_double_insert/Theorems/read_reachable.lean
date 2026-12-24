import Distribution.examples.regression.trace.soundness_sapic_state_double_insert.Replay.read_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateDoubleInsert.read_reachable` of `examples/regression/trace/soundness-sapic-state-double-insert.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_double_insert.read_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateDoubleInsert.deep _root_.SoundnessSapicStateDoubleInsert.read_reachable.deep :=
  SoundnessSapicStateDoubleInsert.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_double_insert.read_reachable.holds via SoundnessSapicStateDoubleInsert.Replay.proof
