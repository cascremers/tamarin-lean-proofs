import Distribution.examples.regression.trace.soundness_sapic_progress_let.Replay.recv_pair
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicProgressLet.recv_pair` of `examples/regression/trace/soundness-sapic-progress-let.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.recv_pair.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicProgressLet.deep _root_.SoundnessSapicProgressLet.recv_pair.deep :=
  SoundnessSapicProgressLet.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.recv_pair.fails via SoundnessSapicProgressLet.Replay.refutation
