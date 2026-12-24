import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Proofs
import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorPatterns.correct_results` of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.correct_results.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorPatterns.deep _root_.SoundnessSapicDestructorPatterns.correct_results.deep :=
  SoundnessSapicDestructorPatterns.correct_results.semantics_iff.2 SoundnessSapicDestructorPatterns.correct_results_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.correct_results.holds via SoundnessSapicDestructorPatterns.correct_results_proof
