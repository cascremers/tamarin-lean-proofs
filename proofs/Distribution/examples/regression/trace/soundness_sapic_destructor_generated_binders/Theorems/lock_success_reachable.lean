import Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.Replay.lock_success_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorGeneratedBinders.lock_success_reachable` of `examples/regression/trace/soundness-sapic-destructor-generated-binders.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.lock_success_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorGeneratedBinders.deep _root_.SoundnessSapicDestructorGeneratedBinders.lock_success_reachable.deep :=
  SoundnessSapicDestructorGeneratedBinders.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.lock_success_reachable.holds via SoundnessSapicDestructorGeneratedBinders.Replay.proof
