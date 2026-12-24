import Distribution.examples.regression.trace.soundness_sapic_state_phases.Replay.parallel_completed
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStatePhases.parallel_completed` of `examples/regression/trace/soundness-sapic-state-phases.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.parallel_completed.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStatePhases.deep _root_.SoundnessSapicStatePhases.parallel_completed.deep :=
  SoundnessSapicStatePhases.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_phases.parallel_completed.holds via SoundnessSapicStatePhases.Replay.proof
