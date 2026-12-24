import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Replay.second_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorPatterns.second_reachable` of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.second_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorPatterns.deep _root_.SoundnessSapicDestructorPatterns.second_reachable.deep :=
  SoundnessSapicDestructorPatterns.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.second_reachable.holds via SoundnessSapicDestructorPatterns.Replay.proof
