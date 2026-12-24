import Distribution.examples.regression.trace.manual_variant_action_alignment.Variants.AC_BACKTRACK.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment_AC_BACKTRACK.false_safety` of `examples/regression/trace/manual-variant-action-alignment+AC_BACKTRACK.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_AC_BACKTRACK.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment_AC_BACKTRACK.deep _root_.ManualVariantActionAlignment_AC_BACKTRACK.false_safety.deep :=
  ManualVariantActionAlignment_AC_BACKTRACK.false_safety_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_AC_BACKTRACK.false_safety.fails via ManualVariantActionAlignment_AC_BACKTRACK.false_safety_refutation
