import Distribution.examples.regression.trace.MinValueEq.Replay.WrongEquality
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MinValueEq.WrongEquality` of `examples/regression/trace/MinValueEq.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.MinValueEq.WrongEquality.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MinValueEq.deep _root_.MinValueEq.WrongEquality.deep :=
  MinValueEq.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.MinValueEq.WrongEquality.fails via MinValueEq.Replay.refutation
