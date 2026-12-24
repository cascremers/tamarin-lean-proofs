import Distribution.examples.regression.trace.issue914.Replay.secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Issue914.secrecy` of `examples/regression/trace/issue914.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue914.secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Issue914.deep _root_.Issue914.secrecy.deep :=
  Issue914.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue914.secrecy.fails via Issue914.Replay.refutation
