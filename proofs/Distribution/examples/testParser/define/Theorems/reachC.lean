import Distribution.examples.testParser.define.Proofs
import Distribution.examples.testParser.define.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `define.reachC` of `examples/testParser/define.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.testParser.define.reachC.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.define.deep _root_.define.reachC.deep :=
  fun h => define.reachC_proof (define.reachC.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.testParser.define.reachC.fails via define.reachC_proof
