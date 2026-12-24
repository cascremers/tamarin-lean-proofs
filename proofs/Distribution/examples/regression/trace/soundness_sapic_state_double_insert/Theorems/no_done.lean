import Distribution.examples.regression.trace.soundness_sapic_state_double_insert.Replay.no_done
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateDoubleInsert.no_done` of `examples/regression/trace/soundness-sapic-state-double-insert.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_double_insert.no_done.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateDoubleInsert.deep _root_.SoundnessSapicStateDoubleInsert.no_done.deep :=
  SoundnessSapicStateDoubleInsert.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_double_insert.no_done.fails via SoundnessSapicStateDoubleInsert.Replay.refutation
