import Distribution.examples.regression.trace.soundness_induction_empty_equality.Proofs
import Distribution.examples.regression.trace.soundness_induction_empty_equality.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessInductionEmptyEquality.true_induction` of `examples/regression/trace/soundness-induction-empty-equality.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.true_induction.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessInductionEmptyEquality.deep _root_.SoundnessInductionEmptyEquality.true_induction.deep :=
  SoundnessInductionEmptyEquality.true_induction.semantics_iff.2 SoundnessInductionEmptyEquality.true_induction_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.true_induction.holds via SoundnessInductionEmptyEquality.true_induction_proof
