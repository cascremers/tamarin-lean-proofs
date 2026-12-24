import Distribution.examples.regression.trace.manual_variant_action_alignment.Variants.PROPAGATION.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantActionAlignment_PROPAGATION.backtrack` of `examples/regression/trace/manual-variant-action-alignment+PROPAGATION.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_PROPAGATION.backtrack.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantActionAlignment_PROPAGATION.deep _root_.ManualVariantActionAlignment_PROPAGATION.backtrack.deep :=
  ManualVariantActionAlignment_PROPAGATION.backtrack_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_action_alignment_PROPAGATION.backtrack.holds via ManualVariantActionAlignment_PROPAGATION.backtrack_proof
