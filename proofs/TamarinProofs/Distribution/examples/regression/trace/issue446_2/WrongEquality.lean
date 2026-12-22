import TamarinSemanticsHolds.TamarinReplay.examples.regression.trace.issue446_2.WrongEquality

theorem TamarinProofs.Distribution.examples.regression.trace.issue446_2.WrongEquality.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MinValueEq.deep _root_.MinValueEq.WrongEquality.deep :=
  _root_.MinValueEq.WrongEquality.fails
