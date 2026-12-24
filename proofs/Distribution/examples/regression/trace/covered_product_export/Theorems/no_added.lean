import Distribution.examples.regression.trace.covered_product_export.Replay.no_added
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CoveredProductExport.no_added` of `examples/regression/trace/covered-product-export.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.covered_product_export.no_added.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CoveredProductExport.deep _root_.CoveredProductExport.no_added.deep :=
  CoveredProductExport.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.covered_product_export.no_added.fails via CoveredProductExport.Replay.refutation
