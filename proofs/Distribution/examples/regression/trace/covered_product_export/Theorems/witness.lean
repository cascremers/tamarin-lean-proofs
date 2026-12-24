import Distribution.examples.regression.trace.covered_product_export.Replay.witness
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CoveredProductExport.witness` of `examples/regression/trace/covered-product-export.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.covered_product_export.witness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CoveredProductExport.deep _root_.CoveredProductExport.witness.deep :=
  CoveredProductExport.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.covered_product_export.witness.holds via CoveredProductExport.Replay.proof
