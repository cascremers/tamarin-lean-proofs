import Distribution.examples.regression.trace.issue519.Replay.secret_msgVar
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `issue519.secret_msgVar` of `examples/regression/trace/issue519.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue519.secret_msgVar.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.issue519.deep _root_.issue519.secret_msgVar.deep :=
  issue519.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue519.secret_msgVar.fails via issue519.Replay.refutation
