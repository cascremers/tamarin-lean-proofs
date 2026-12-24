import Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessDHProductsOutsideExponents.stored_unit_never` of `examples/regression/trace/soundness-dh-products-outside-exponents.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.stored_unit_never.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessDHProductsOutsideExponents.deep _root_.SoundnessDHProductsOutsideExponents.stored_unit_never.deep :=
  SoundnessDHProductsOutsideExponents.Replay.At6.Claim3.stored_unit_never_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.stored_unit_never.fails via SoundnessDHProductsOutsideExponents.Replay.At6.Claim3.stored_unit_never_refutation
