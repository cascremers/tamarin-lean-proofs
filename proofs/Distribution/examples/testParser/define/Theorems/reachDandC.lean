import Distribution.examples.testParser.define.Proofs
import Distribution.examples.testParser.define.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `define.reachDandC` of `examples/testParser/define.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.testParser.define.reachDandC.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.define.deep _root_.define.reachDandC.deep :=
  fun h => define.reachDandC_proof (define.reachDandC.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.testParser.define.reachDandC.fails via define.reachDandC_proof
