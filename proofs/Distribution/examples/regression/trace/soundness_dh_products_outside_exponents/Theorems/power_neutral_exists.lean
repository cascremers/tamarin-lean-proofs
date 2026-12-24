import Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessDHProductsOutsideExponents.power_neutral_exists` of `examples/regression/trace/soundness-dh-products-outside-exponents.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.power_neutral_exists.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessDHProductsOutsideExponents.deep _root_.SoundnessDHProductsOutsideExponents.power_neutral_exists.deep :=
  SoundnessDHProductsOutsideExponents.Replay.At12.Claim6.power_neutral_exists_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_dh_products_outside_exponents.power_neutral_exists.holds via SoundnessDHProductsOutsideExponents.Replay.At12.Claim6.power_neutral_exists_proof
