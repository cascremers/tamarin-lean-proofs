import Distribution.examples.regression.trace.issue708.Proofs
import Distribution.examples.regression.trace.issue708.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `test_state.AlwaysOldOrNew` of `examples/regression/trace/issue708.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue708.AlwaysOldOrNew.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.test_state.deep _root_.test_state.AlwaysOldOrNew.deep :=
  test_state.AlwaysOldOrNew.semantics_iff.2 test_state.AlwaysOldOrNew_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue708.AlwaysOldOrNew.holds via test_state.AlwaysOldOrNew_proof
