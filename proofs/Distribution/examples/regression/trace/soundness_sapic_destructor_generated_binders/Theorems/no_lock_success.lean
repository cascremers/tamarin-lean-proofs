import Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.Replay.no_lock_success
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorGeneratedBinders.no_lock_success` of `examples/regression/trace/soundness-sapic-destructor-generated-binders.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.no_lock_success.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorGeneratedBinders.deep _root_.SoundnessSapicDestructorGeneratedBinders.no_lock_success.deep :=
  SoundnessSapicDestructorGeneratedBinders.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_generated_binders.no_lock_success.fails via SoundnessSapicDestructorGeneratedBinders.Replay.refutation
