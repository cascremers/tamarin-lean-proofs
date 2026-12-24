import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Proofs
import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorPatterns.constant_no_result` of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.constant_no_result.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorPatterns.deep _root_.SoundnessSapicDestructorPatterns.constant_no_result.deep :=
  SoundnessSapicDestructorPatterns.constant_no_result.semantics_iff.2 SoundnessSapicDestructorPatterns.constant_no_result_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.constant_no_result.holds via SoundnessSapicDestructorPatterns.constant_no_result_proof
