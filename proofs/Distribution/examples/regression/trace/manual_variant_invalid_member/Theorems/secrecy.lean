import Distribution.examples.regression.trace.manual_variant_invalid_member.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ManualVariantInvalidMember.secrecy` of `examples/regression/trace/manual-variant-invalid-member.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.manual_variant_invalid_member.secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ManualVariantInvalidMember.deep _root_.ManualVariantInvalidMember.secrecy.deep :=
  ManualVariantInvalidMember.secrecy_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.manual_variant_invalid_member.secrecy.fails via ManualVariantInvalidMember.secrecy_refutation
