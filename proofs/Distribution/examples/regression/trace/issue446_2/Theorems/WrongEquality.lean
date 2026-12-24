import Distribution.examples.regression.trace.issue446_2.Replay.WrongEquality
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MinValueEq.WrongEquality` of `examples/regression/trace/issue446-2.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.issue446_2.WrongEquality.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MinValueEq.deep _root_.MinValueEq.WrongEquality.deep :=
  MinValueEq.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.issue446_2.WrongEquality.fails via MinValueEq.Replay.refutation
