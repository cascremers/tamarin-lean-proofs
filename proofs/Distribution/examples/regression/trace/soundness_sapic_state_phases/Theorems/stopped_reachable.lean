import Distribution.examples.regression.trace.soundness_sapic_state_phases.Replay.stopped_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStatePhases.stopped_reachable` of `examples/regression/trace/soundness-sapic-state-phases.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.stopped_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStatePhases.deep _root_.SoundnessSapicStatePhases.stopped_reachable.deep :=
  SoundnessSapicStatePhases.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.stopped_reachable.holds via SoundnessSapicStatePhases.Replay.proof
