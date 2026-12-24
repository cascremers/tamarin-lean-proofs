import Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessDHProductsOutsideExponents.matched_nested_unit_never` of `examples/regression/trace/soundness-dh-products-outside-exponents.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.matched_nested_unit_never.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessDHProductsOutsideExponents.deep _root_.SoundnessDHProductsOutsideExponents.matched_nested_unit_never.deep :=
  SoundnessDHProductsOutsideExponents.Replay.At11.Claim5.matched_nested_unit_never_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.matched_nested_unit_never.fails via SoundnessDHProductsOutsideExponents.Replay.At11.Claim5.matched_nested_unit_never_refutation
