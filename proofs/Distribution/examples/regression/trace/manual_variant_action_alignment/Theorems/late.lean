import Distribution.examples.regression.trace.manual_variant_action_alignment.Replay.late
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment.late` of `examples/regression/trace/manual-variant-action-alignment.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment.late.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment.deep _root_.ManualVariantActionAlignment.late.deep :=
  ManualVariantActionAlignment.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment.late.holds via ManualVariantActionAlignment.Replay.proof
