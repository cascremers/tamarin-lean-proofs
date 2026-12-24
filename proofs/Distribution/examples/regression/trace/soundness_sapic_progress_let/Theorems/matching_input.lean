import Distribution.examples.regression.trace.soundness_sapic_progress_let.Replay.matching_input
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicProgressLet.matching_input` of `examples/regression/trace/soundness-sapic-progress-let.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.matching_input.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicProgressLet.deep _root_.SoundnessSapicProgressLet.matching_input.deep :=
  SoundnessSapicProgressLet.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.matching_input.holds via SoundnessSapicProgressLet.Replay.proof
