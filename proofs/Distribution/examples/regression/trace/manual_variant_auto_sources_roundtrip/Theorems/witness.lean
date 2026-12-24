import Distribution.examples.regression.trace.manual_variant_auto_sources_roundtrip.Replay.witness
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantAutoSourcesRoundtrip.witness` of `examples/regression/trace/manual-variant-auto-sources-roundtrip.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_auto_sources_roundtrip.witness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantAutoSourcesRoundtrip.deep _root_.ManualVariantAutoSourcesRoundtrip.witness.deep :=
  ManualVariantAutoSourcesRoundtrip.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_auto_sources_roundtrip.witness.holds via ManualVariantAutoSourcesRoundtrip.Replay.proof
