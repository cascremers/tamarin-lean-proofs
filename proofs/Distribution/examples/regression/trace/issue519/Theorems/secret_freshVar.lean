import Distribution.examples.regression.trace.issue519.Replay.secret_freshVar
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `issue519.secret_freshVar` of `examples/regression/trace/issue519.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue519.secret_freshVar.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.issue519.deep _root_.issue519.secret_freshVar.deep :=
  issue519.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue519.secret_freshVar.fails via issue519.Replay.refutation
