import Distribution.examples.regression.trace.manual_variant_action_alignment.Replay.backtrack
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment.backtrack` of `examples/regression/trace/manual-variant-action-alignment.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment.backtrack.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment.deep _root_.ManualVariantActionAlignment.backtrack.deep :=
  ManualVariantActionAlignment.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment.backtrack.holds via ManualVariantActionAlignment.Replay.proof
