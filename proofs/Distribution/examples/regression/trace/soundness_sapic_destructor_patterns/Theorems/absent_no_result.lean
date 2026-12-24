import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Proofs
import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorPatterns.absent_no_result` of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.absent_no_result.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorPatterns.deep _root_.SoundnessSapicDestructorPatterns.absent_no_result.deep :=
  SoundnessSapicDestructorPatterns.absent_no_result.semantics_iff.2 SoundnessSapicDestructorPatterns.absent_no_result_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.absent_no_result.holds via SoundnessSapicDestructorPatterns.absent_no_result_proof
