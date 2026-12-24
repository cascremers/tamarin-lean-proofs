import Distribution.examples.regression.trace.soundness_sapic_state_supported.Replay.completed
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateSupported.completed` of `examples/regression/trace/soundness-sapic-state-supported.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_supported.completed.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateSupported.deep _root_.SoundnessSapicStateSupported.completed.deep :=
  SoundnessSapicStateSupported.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_supported.completed.holds via SoundnessSapicStateSupported.Replay.proof
