import Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.Replay.unboxed
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorNonvariableResult.unboxed` of `examples/regression/trace/soundness-sapic-destructor-nonvariable-result.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.unboxed.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorNonvariableResult.deep _root_.SoundnessSapicDestructorNonvariableResult.unboxed.deep :=
  SoundnessSapicDestructorNonvariableResult.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.unboxed.holds via SoundnessSapicDestructorNonvariableResult.Replay.proof
