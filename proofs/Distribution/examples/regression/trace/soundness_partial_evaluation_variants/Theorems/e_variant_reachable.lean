import Distribution.examples.regression.trace.soundness_partial_evaluation_variants.Replay.e_variant_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessPartialEvaluationVariants.e_variant_reachable` of `examples/regression/trace/soundness-partial-evaluation-variants.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_partial_evaluation_variants.e_variant_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessPartialEvaluationVariants.deep _root_.SoundnessPartialEvaluationVariants.e_variant_reachable.deep :=
  SoundnessPartialEvaluationVariants.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_partial_evaluation_variants.e_variant_reachable.holds via SoundnessPartialEvaluationVariants.Replay.proof
