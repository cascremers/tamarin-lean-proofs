import Generated.SemanticResults.Distribution.examples.regression.trace.issue519.Replay.secret_freshVar

theorem TamarinProofs.Distribution.examples.regression.trace.issue519.secret_freshVar.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.issue519.deep _root_.issue519.secret_freshVar.deep :=
  _root_.issue519.secret_freshVar.fails
