import Distribution.examples.regression.trace.manual_variant_singleton.Replay.annotated
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantSingleton.annotated` of `examples/regression/trace/manual-variant-singleton.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.annotated.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantSingleton.deep _root_.ManualVariantSingleton.annotated.deep :=
  ManualVariantSingleton.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.annotated.holds via ManualVariantSingleton.Replay.proof
