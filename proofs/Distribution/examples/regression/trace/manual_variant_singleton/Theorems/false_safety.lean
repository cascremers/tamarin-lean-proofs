import Distribution.examples.regression.trace.manual_variant_singleton.Replay.false_safety
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantSingleton.false_safety` of `examples/regression/trace/manual-variant-singleton.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantSingleton.deep _root_.ManualVariantSingleton.false_safety.deep :=
  ManualVariantSingleton.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_singleton.false_safety.fails via ManualVariantSingleton.Replay.refutation
