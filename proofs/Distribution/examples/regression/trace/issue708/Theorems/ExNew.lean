import Distribution.examples.regression.trace.issue708.Replay.ExNew
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `test_state.ExNew` of `examples/regression/trace/issue708.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue708.ExNew.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.test_state.deep _root_.test_state.ExNew.deep :=
  test_state.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue708.ExNew.holds via test_state.Replay.proof
