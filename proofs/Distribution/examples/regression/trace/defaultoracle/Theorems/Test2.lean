import Distribution.examples.regression.trace.defaultoracle.Replay.Test2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DefaultOracle.Test2` of `examples/regression/trace/defaultoracle.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.defaultoracle.Test2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DefaultOracle.deep _root_.DefaultOracle.Test2.deep :=
  DefaultOracle.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.defaultoracle.Test2.holds via DefaultOracle.Replay.proof
