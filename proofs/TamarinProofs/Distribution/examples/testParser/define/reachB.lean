import Distribution.examples.testParser.define.Proofs
import Generated.Correspondence.Distribution.examples.testParser.define.Theory
import TamarinDyLean.SemanticsHolds

/-- `define.reachB` of `examples/testParser/define.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.testParser.define.reachB.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.define.deep _root_.define.reachB.deep :=
  fun h => define.reachB_proof (define.reachB.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.testParser.define.reachB.fails via define.reachB_proof
