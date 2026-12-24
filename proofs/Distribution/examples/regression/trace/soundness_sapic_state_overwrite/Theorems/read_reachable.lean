import Distribution.examples.regression.trace.soundness_sapic_state_overwrite.Replay.read_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicStateOverwrite.read_reachable` of `examples/regression/trace/soundness-sapic-state-overwrite.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_overwrite.read_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateOverwrite.deep _root_.SoundnessSapicStateOverwrite.read_reachable.deep :=
  SoundnessSapicStateOverwrite.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_overwrite.read_reachable.holds via SoundnessSapicStateOverwrite.Replay.proof
