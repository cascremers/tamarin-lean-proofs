import Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.Replay.invalid_fails
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorAlternatives.invalid_fails` of `examples/regression/trace/soundness-sapic-destructor-alternatives.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.invalid_fails.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorAlternatives.deep _root_.SoundnessSapicDestructorAlternatives.invalid_fails.deep :=
  SoundnessSapicDestructorAlternatives.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.invalid_fails.holds via SoundnessSapicDestructorAlternatives.Replay.proof
