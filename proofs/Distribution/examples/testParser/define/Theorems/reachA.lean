import Distribution.examples.testParser.define.Proofs
import Distribution.examples.testParser.define.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `define.reachA` of `examples/testParser/define.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.testParser.define.reachA.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.define.deep _root_.define.reachA.deep :=
  fun h => define.reachA_proof (define.reachA.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.testParser.define.reachA.fails via define.reachA_proof
