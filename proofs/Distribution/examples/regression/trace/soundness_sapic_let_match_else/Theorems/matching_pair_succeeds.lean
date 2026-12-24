import Distribution.examples.regression.trace.soundness_sapic_let_match_else.Replay.matching_pair_succeeds
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicLetMatchElse.matching_pair_succeeds` of `examples/regression/trace/soundness-sapic-let-match-else.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_let_match_else.matching_pair_succeeds.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicLetMatchElse.deep _root_.SoundnessSapicLetMatchElse.matching_pair_succeeds.deep :=
  SoundnessSapicLetMatchElse.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_let_match_else.matching_pair_succeeds.holds via SoundnessSapicLetMatchElse.Replay.proof
