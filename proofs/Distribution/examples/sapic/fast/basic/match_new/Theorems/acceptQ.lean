import Distribution.examples.sapic.fast.basic.match_new.Replay.acceptQ
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Test.acceptQ` of `examples/sapic/fast/basic/match_new.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.match_new.acceptQ.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Test.deep _root_.Test.acceptQ.deep :=
  Test.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.match_new.acceptQ.holds via Test.Replay.proof
