import Distribution.examples.regression.trace.issue905.Replay.L1
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Em3A.L1` of `examples/regression/trace/issue905.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue905.L1.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Em3A.deep _root_.Em3A.L1.deep :=
  Em3A.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue905.L1.fails via Em3A.Replay.refutation
