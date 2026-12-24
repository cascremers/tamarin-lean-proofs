import Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.Proofs
import Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicNestedDestructorProgress.no_wrong` of `examples/regression/trace/soundness-sapic-nested-destructor-progress.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.no_wrong.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicNestedDestructorProgress.deep _root_.SoundnessSapicNestedDestructorProgress.no_wrong.deep :=
  SoundnessSapicNestedDestructorProgress.no_wrong.semantics_iff.2 SoundnessSapicNestedDestructorProgress.no_wrong_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.no_wrong.holds via SoundnessSapicNestedDestructorProgress.no_wrong_proof
