import Distribution.examples.regression.trace.manual_variant_action_alignment.Replay.false_safety
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment.false_safety` of `examples/regression/trace/manual-variant-action-alignment.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment.deep _root_.ManualVariantActionAlignment.false_safety.deep :=
  ManualVariantActionAlignment.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment.false_safety.fails via ManualVariantActionAlignment.Replay.refutation
