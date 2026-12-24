import Distribution.examples.regression.trace.manual_variant_action_alignment.Variants.PINNED_AC.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment_PINNED_AC.false_safety` of `examples/regression/trace/manual-variant-action-alignment+PINNED_AC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_PINNED_AC.false_safety.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment_PINNED_AC.deep _root_.ManualVariantActionAlignment_PINNED_AC.false_safety.deep :=
  ManualVariantActionAlignment_PINNED_AC.false_safety_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_PINNED_AC.false_safety.fails via ManualVariantActionAlignment_PINNED_AC.false_safety_refutation
