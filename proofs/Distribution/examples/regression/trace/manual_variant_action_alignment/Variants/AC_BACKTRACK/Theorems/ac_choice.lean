import Distribution.examples.regression.trace.manual_variant_action_alignment.Variants.AC_BACKTRACK.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment_AC_BACKTRACK.ac_choice` of `examples/regression/trace/manual-variant-action-alignment+AC_BACKTRACK.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_AC_BACKTRACK.ac_choice.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment_AC_BACKTRACK.deep _root_.ManualVariantActionAlignment_AC_BACKTRACK.ac_choice.deep :=
  ManualVariantActionAlignment_AC_BACKTRACK.ac_choice_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_AC_BACKTRACK.ac_choice.holds via ManualVariantActionAlignment_AC_BACKTRACK.ac_choice_proof
