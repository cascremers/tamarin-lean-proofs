import TamarinSemanticsHolds.TamarinTestsTrace.Issue326Proofs

theorem TamarinProofs.Distribution.examples.regression.trace.issue326.notrace_ofcourse.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MINIMAL.deep _root_.MINIMAL.notrace_ofcourse.deep :=
  _root_.MINIMAL.notrace_ofcourse.fails
