import Distribution.examples.regression.trace.issue708.Proofs
import Distribution.examples.regression.trace.issue708.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `test_state.OldThenNew` of `examples/regression/trace/issue708.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue708.OldThenNew.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.test_state.deep _root_.test_state.OldThenNew.deep :=
  test_state.OldThenNew.semantics_iff.2 test_state.OldThenNew_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue708.OldThenNew.holds via test_state.OldThenNew_proof
