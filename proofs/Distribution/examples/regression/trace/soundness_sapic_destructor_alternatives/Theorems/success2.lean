import Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.Replay.success2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorAlternatives.success2` of `examples/regression/trace/soundness-sapic-destructor-alternatives.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.success2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorAlternatives.deep _root_.SoundnessSapicDestructorAlternatives.success2.deep :=
  SoundnessSapicDestructorAlternatives.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.success2.holds via SoundnessSapicDestructorAlternatives.Replay.proof
