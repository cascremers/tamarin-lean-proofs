import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Proofs
import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorPatterns.overlap_no_failure` of `examples/regression/trace/soundness-sapic-destructor-patterns.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.overlap_no_failure.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorPatterns.deep _root_.SoundnessSapicDestructorPatterns.overlap_no_failure.deep :=
  SoundnessSapicDestructorPatterns.overlap_no_failure.semantics_iff.2 SoundnessSapicDestructorPatterns.overlap_no_failure_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.overlap_no_failure.holds via SoundnessSapicDestructorPatterns.overlap_no_failure_proof
