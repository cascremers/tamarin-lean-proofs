import Distribution.examples.regression.trace.manual_variant_action_alignment.Variants.LATE_PINNED_AC.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment_LATE_PINNED_AC.backtrack` of `examples/regression/trace/manual-variant-action-alignment+LATE_PINNED_AC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_LATE_PINNED_AC.backtrack.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment_LATE_PINNED_AC.deep _root_.ManualVariantActionAlignment_LATE_PINNED_AC.backtrack.deep :=
  ManualVariantActionAlignment_LATE_PINNED_AC.backtrack_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_LATE_PINNED_AC.backtrack.holds via ManualVariantActionAlignment_LATE_PINNED_AC.backtrack_proof
