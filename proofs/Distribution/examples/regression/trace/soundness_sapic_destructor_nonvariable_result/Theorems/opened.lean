import Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.Replay.opened
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorNonvariableResult.opened` of `examples/regression/trace/soundness-sapic-destructor-nonvariable-result.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.opened.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorNonvariableResult.deep _root_.SoundnessSapicDestructorNonvariableResult.opened.deep :=
  SoundnessSapicDestructorNonvariableResult.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.opened.holds via SoundnessSapicDestructorNonvariableResult.Replay.proof
