import Distribution.examples.regression.trace.soundness_manual_variants_complete.Replay.secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessManualVariantsComplete.secrecy` of `examples/regression/trace/soundness-manual-variants-complete.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_manual_variants_complete.secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessManualVariantsComplete.deep _root_.SoundnessManualVariantsComplete.secrecy.deep :=
  SoundnessManualVariantsComplete.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_manual_variants_complete.secrecy.fails via SoundnessManualVariantsComplete.Replay.refutation
