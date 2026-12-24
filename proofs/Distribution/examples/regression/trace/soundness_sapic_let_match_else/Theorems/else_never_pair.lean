import Distribution.examples.regression.trace.soundness_sapic_let_match_else.Replay.else_never_pair
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicLetMatchElse.else_never_pair` of `examples/regression/trace/soundness-sapic-let-match-else.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_let_match_else.else_never_pair.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicLetMatchElse.deep _root_.SoundnessSapicLetMatchElse.else_never_pair.deep :=
  SoundnessSapicLetMatchElse.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_let_match_else.else_never_pair.fails via SoundnessSapicLetMatchElse.Replay.refutation
