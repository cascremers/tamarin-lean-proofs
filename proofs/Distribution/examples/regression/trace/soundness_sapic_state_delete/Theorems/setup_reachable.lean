import Distribution.examples.regression.trace.soundness_sapic_state_delete.Replay.setup_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateDelete.setup_reachable` of `examples/regression/trace/soundness-sapic-state-delete.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_delete.setup_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateDelete.deep _root_.SoundnessSapicStateDelete.setup_reachable.deep :=
  SoundnessSapicStateDelete.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_delete.setup_reachable.holds via SoundnessSapicStateDelete.Replay.proof
