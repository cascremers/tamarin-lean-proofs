import Distribution.examples.regression.trace.soundness_induction_empty_equality.Proofs
import Distribution.examples.regression.trace.soundness_induction_empty_equality.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessInductionEmptyEquality.action_conjunction` of `examples/regression/trace/soundness-induction-empty-equality.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.action_conjunction.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessInductionEmptyEquality.deep _root_.SoundnessInductionEmptyEquality.action_conjunction.deep :=
  SoundnessInductionEmptyEquality.action_conjunction.semantics_iff.2 SoundnessInductionEmptyEquality.action_conjunction_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_induction_empty_equality.action_conjunction.holds via SoundnessInductionEmptyEquality.action_conjunction_proof
