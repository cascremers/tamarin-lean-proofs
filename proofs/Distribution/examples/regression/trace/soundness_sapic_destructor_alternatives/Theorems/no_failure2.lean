import Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.Proofs
import Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicDestructorAlternatives.no_failure2` of `examples/regression/trace/soundness-sapic-destructor-alternatives.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.no_failure2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicDestructorAlternatives.deep _root_.SoundnessSapicDestructorAlternatives.no_failure2.deep :=
  SoundnessSapicDestructorAlternatives.no_failure2.semantics_iff.2 SoundnessSapicDestructorAlternatives.no_failure2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.no_failure2.holds via SoundnessSapicDestructorAlternatives.no_failure2_proof
