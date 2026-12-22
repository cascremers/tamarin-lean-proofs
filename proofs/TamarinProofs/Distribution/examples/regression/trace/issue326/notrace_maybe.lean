import TamarinSemanticsHolds.TamarinTestsTrace.Issue326Proofs

theorem TamarinProofs.Distribution.examples.regression.trace.issue326.notrace_maybe.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MINIMAL.deep _root_.MINIMAL.notrace_maybe.deep :=
  _root_.MINIMAL.notrace_maybe.fails
