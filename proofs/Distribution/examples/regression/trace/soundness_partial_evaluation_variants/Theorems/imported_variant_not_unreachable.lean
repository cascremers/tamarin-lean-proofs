import Distribution.examples.regression.trace.soundness_partial_evaluation_variants.Replay.imported_variant_not_unreachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessPartialEvaluationVariants.imported_variant_not_unreachable` of `examples/regression/trace/soundness-partial-evaluation-variants.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_partial_evaluation_variants.imported_variant_not_unreachable.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessPartialEvaluationVariants.deep _root_.SoundnessPartialEvaluationVariants.imported_variant_not_unreachable.deep :=
  SoundnessPartialEvaluationVariants.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_partial_evaluation_variants.imported_variant_not_unreachable.fails via SoundnessPartialEvaluationVariants.Replay.refutation
