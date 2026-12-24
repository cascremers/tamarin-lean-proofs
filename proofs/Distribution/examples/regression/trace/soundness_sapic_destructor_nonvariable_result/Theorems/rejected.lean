import Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.Replay.rejected
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorNonvariableResult.rejected` of `examples/regression/trace/soundness-sapic-destructor-nonvariable-result.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.rejected.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorNonvariableResult.deep _root_.SoundnessSapicDestructorNonvariableResult.rejected.deep :=
  SoundnessSapicDestructorNonvariableResult.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.rejected.holds via SoundnessSapicDestructorNonvariableResult.Replay.proof
