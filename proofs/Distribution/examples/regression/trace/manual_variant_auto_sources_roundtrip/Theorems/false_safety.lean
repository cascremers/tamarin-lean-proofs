import Distribution.examples.regression.trace.manual_variant_auto_sources_roundtrip.Replay.false_safety
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantAutoSourcesRoundtrip.false_safety` of `examples/regression/trace/manual-variant-auto-sources-roundtrip.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_auto_sources_roundtrip.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantAutoSourcesRoundtrip.deep _root_.ManualVariantAutoSourcesRoundtrip.false_safety.deep :=
  ManualVariantAutoSourcesRoundtrip.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_auto_sources_roundtrip.false_safety.fails via ManualVariantAutoSourcesRoundtrip.Replay.refutation
