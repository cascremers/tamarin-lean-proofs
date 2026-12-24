import Generated.SemanticResults.Distribution.examples.regression.trace.MinValueEq.Replay.WrongEquality

theorem TamarinProofs.Distribution.examples.regression.trace.MinValueEq.WrongEquality.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MinValueEq.deep _root_.MinValueEq.WrongEquality.deep :=
  _root_.MinValueEq.WrongEquality.fails
