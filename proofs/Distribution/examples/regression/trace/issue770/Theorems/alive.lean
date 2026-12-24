import Distribution.examples.regression.trace.issue770.Replay.alive
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Issue770.alive` of `examples/regression/trace/issue770.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue770.alive.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Issue770.deep _root_.Issue770.alive.deep :=
  Issue770.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue770.alive.fails via Issue770.Replay.refutation
