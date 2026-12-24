import Distribution.examples.regression.trace.manual_variant_action_alignment.Variants.PROPAGATION.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment_PROPAGATION.ac_choice` of `examples/regression/trace/manual-variant-action-alignment+PROPAGATION.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_PROPAGATION.ac_choice.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment_PROPAGATION.deep _root_.ManualVariantActionAlignment_PROPAGATION.ac_choice.deep :=
  ManualVariantActionAlignment_PROPAGATION.ac_choice_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_PROPAGATION.ac_choice.holds via ManualVariantActionAlignment_PROPAGATION.ac_choice_proof
