import TamarinSemanticsHolds.TamarinTests.RegIssue904Proofs

theorem TamarinProofs.Distribution.examples.regression.trace.issue904.secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MarkerSecrecy.deep _root_.MarkerSecrecy.secret.deep :=
  _root_.MarkerSecrecy.secret.holds
