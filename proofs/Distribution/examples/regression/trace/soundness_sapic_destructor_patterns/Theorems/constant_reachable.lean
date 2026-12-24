import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Replay.constant_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorPatterns.constant_reachable` of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.constant_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorPatterns.deep _root_.SoundnessSapicDestructorPatterns.constant_reachable.deep :=
  SoundnessSapicDestructorPatterns.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.constant_reachable.holds via SoundnessSapicDestructorPatterns.Replay.proof
