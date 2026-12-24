import Distribution.examples.regression.trace.manual_variant_singleton.Replay.macro
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantSingleton.macro` of `examples/regression/trace/manual-variant-singleton.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.macro.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantSingleton.deep _root_.ManualVariantSingleton.macro.deep :=
  ManualVariantSingleton.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.macro.holds via ManualVariantSingleton.Replay.proof
