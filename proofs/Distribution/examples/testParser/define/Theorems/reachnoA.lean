import Distribution.examples.testParser.define.Replay.reachnoA
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `define.reachnoA` of `examples/testParser/define.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.testParser.define.reachnoA.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.define.deep _root_.define.reachnoA.deep :=
  define.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.testParser.define.reachnoA.holds via define.Replay.proof
