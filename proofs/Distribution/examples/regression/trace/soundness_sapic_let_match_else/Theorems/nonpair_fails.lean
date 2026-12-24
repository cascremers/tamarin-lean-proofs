import Distribution.examples.regression.trace.soundness_sapic_let_match_else.Replay.nonpair_fails
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicLetMatchElse.nonpair_fails` of `examples/regression/trace/soundness-sapic-let-match-else.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_let_match_else.nonpair_fails.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicLetMatchElse.deep _root_.SoundnessSapicLetMatchElse.nonpair_fails.deep :=
  SoundnessSapicLetMatchElse.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_let_match_else.nonpair_fails.holds via SoundnessSapicLetMatchElse.Replay.proof
