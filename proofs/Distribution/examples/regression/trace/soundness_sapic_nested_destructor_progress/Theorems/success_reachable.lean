import Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.Replay.success_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructorProgress.success_reachable` of `examples/regression/trace/soundness-sapic-nested-destructor-progress.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.success_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructorProgress.deep _root_.SoundnessSapicNestedDestructorProgress.success_reachable.deep :=
  SoundnessSapicNestedDestructorProgress.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.success_reachable.holds via SoundnessSapicNestedDestructorProgress.Replay.proof
