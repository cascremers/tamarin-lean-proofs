import Distribution.examples.regression.trace.soundness_sapic_progress_let.Replay.recv_nonpair
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicProgressLet.recv_nonpair` of `examples/regression/trace/soundness-sapic-progress-let.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.recv_nonpair.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicProgressLet.deep _root_.SoundnessSapicProgressLet.recv_nonpair.deep :=
  SoundnessSapicProgressLet.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.recv_nonpair.holds via SoundnessSapicProgressLet.Replay.proof
