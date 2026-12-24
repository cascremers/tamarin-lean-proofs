import Distribution.examples.testParser.define.Replay.reachnotB
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `define.reachnotB` of `examples/testParser/define.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.testParser.define.reachnotB.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.define.deep _root_.define.reachnotB.deep :=
  define.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.testParser.define.reachnotB.holds via define.Replay.proof
