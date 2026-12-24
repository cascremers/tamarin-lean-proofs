import Distribution.examples.testParser.define.Proofs
import Distribution.examples.testParser.define.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `define.reachDorC` of `examples/testParser/define.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.testParser.define.reachDorC.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.define.deep _root_.define.reachDorC.deep :=
  fun h => define.reachDorC_proof (define.reachDorC.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.testParser.define.reachDorC.fails via define.reachDorC_proof
