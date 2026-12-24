import Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.Replay.failure_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructorProgress.failure_reachable` of `examples/regression/trace/soundness-sapic-nested-destructor-progress.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.failure_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructorProgress.deep _root_.SoundnessSapicNestedDestructorProgress.failure_reachable.deep :=
  SoundnessSapicNestedDestructorProgress.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.failure_reachable.holds via SoundnessSapicNestedDestructorProgress.Replay.proof
