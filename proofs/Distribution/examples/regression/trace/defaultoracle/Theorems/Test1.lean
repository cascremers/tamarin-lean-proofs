import Distribution.examples.regression.trace.defaultoracle.Replay.Test1
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DefaultOracle.Test1` of `examples/regression/trace/defaultoracle.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.defaultoracle.Test1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DefaultOracle.deep _root_.DefaultOracle.Test1.deep :=
  DefaultOracle.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.defaultoracle.Test1.holds via DefaultOracle.Replay.proof
