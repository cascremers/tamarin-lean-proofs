import Distribution.examples.regression.trace.dh_products_in_exponents.Replay.power_neutral_exists
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DHProductsInExponents.power_neutral_exists` of `examples/regression/trace/dh-products-in-exponents.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.dh_products_in_exponents.power_neutral_exists.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DHProductsInExponents.deep _root_.DHProductsInExponents.power_neutral_exists.deep :=
  DHProductsInExponents.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.dh_products_in_exponents.power_neutral_exists.holds via DHProductsInExponents.Replay.proof
