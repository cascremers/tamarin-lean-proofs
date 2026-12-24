import Distribution.examples.regression.trace.manual_variant_action_alignment.Replay.ac_choice
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment.ac_choice` of `examples/regression/trace/manual-variant-action-alignment.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment.ac_choice.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment.deep _root_.ManualVariantActionAlignment.ac_choice.deep :=
  ManualVariantActionAlignment.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment.ac_choice.holds via ManualVariantActionAlignment.Replay.proof
