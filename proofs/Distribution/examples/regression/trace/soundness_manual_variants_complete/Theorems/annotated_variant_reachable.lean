import Distribution.examples.regression.trace.soundness_manual_variants_complete.Replay.annotated_variant_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessManualVariantsComplete.annotated_variant_reachable` of `examples/regression/trace/soundness-manual-variants-complete.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_manual_variants_complete.annotated_variant_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessManualVariantsComplete.deep _root_.SoundnessManualVariantsComplete.annotated_variant_reachable.deep :=
  SoundnessManualVariantsComplete.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_manual_variants_complete.annotated_variant_reachable.holds via SoundnessManualVariantsComplete.Replay.proof
