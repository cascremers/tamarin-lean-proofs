import Distribution.examples.regression.trace.soundness_sapic_state_delete.Replay.deletion_reaches_else
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateDelete.deletion_reaches_else` of `examples/regression/trace/soundness-sapic-state-delete.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_delete.deletion_reaches_else.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateDelete.deep _root_.SoundnessSapicStateDelete.deletion_reaches_else.deep :=
  SoundnessSapicStateDelete.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_delete.deletion_reaches_else.holds via SoundnessSapicStateDelete.Replay.proof
