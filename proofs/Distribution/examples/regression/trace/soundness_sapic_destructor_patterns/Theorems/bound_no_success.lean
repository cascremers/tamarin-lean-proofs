import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Proofs
import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorPatterns.bound_no_success` of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.bound_no_success.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorPatterns.deep _root_.SoundnessSapicDestructorPatterns.bound_no_success.deep :=
  SoundnessSapicDestructorPatterns.bound_no_success.semantics_iff.2 SoundnessSapicDestructorPatterns.bound_no_success_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.bound_no_success.holds via SoundnessSapicDestructorPatterns.bound_no_success_proof
