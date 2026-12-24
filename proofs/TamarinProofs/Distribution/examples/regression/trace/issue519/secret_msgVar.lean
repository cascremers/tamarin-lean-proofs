import Generated.SemanticResults.Distribution.examples.regression.trace.issue519.Replay.secret_msgVar

theorem TamarinProofs.Distribution.examples.regression.trace.issue519.secret_msgVar.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.issue519.deep _root_.issue519.secret_msgVar.deep :=
  _root_.issue519.secret_msgVar.fails
