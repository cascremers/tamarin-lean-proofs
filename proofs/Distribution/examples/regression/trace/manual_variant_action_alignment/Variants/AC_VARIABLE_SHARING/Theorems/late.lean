import Distribution.examples.regression.trace.manual_variant_action_alignment.Variants.AC_VARIABLE_SHARING.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment_AC_VARIABLE_SHARING.late` of `examples/regression/trace/manual-variant-action-alignment+AC_VARIABLE_SHARING.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_AC_VARIABLE_SHARING.late.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment_AC_VARIABLE_SHARING.deep _root_.ManualVariantActionAlignment_AC_VARIABLE_SHARING.late.deep :=
  ManualVariantActionAlignment_AC_VARIABLE_SHARING.late_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_AC_VARIABLE_SHARING.late.holds via ManualVariantActionAlignment_AC_VARIABLE_SHARING.late_proof
