import Distribution.examples.regression.trace.manual_variant_action_alignment.Variants.PROPAGATION.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment_PROPAGATION.false_safety` of `examples/regression/trace/manual-variant-action-alignment+PROPAGATION.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_PROPAGATION.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment_PROPAGATION.deep _root_.ManualVariantActionAlignment_PROPAGATION.false_safety.deep :=
  ManualVariantActionAlignment_PROPAGATION.false_safety_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_PROPAGATION.false_safety.fails via ManualVariantActionAlignment_PROPAGATION.false_safety_refutation
