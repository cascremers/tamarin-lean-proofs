import Distribution.examples.regression.trace.soundness_induction_empty_equality.Proofs
import Distribution.examples.regression.trace.soundness_induction_empty_equality.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessInductionEmptyEquality.impossible` of `examples/regression/trace/soundness-induction-empty-equality.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.impossible.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessInductionEmptyEquality.deep _root_.SoundnessInductionEmptyEquality.impossible.deep :=
  fun h => SoundnessInductionEmptyEquality.impossible_proof (SoundnessInductionEmptyEquality.impossible.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.impossible.fails via SoundnessInductionEmptyEquality.impossible_proof
