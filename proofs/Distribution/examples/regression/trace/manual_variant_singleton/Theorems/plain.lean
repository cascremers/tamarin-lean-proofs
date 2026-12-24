import Distribution.examples.regression.trace.manual_variant_singleton.Replay.plain
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantSingleton.plain` of `examples/regression/trace/manual-variant-singleton.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.plain.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantSingleton.deep _root_.ManualVariantSingleton.plain.deep :=
  ManualVariantSingleton.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.plain.holds via ManualVariantSingleton.Replay.proof
