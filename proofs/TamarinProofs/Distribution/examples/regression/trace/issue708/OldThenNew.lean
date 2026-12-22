import TamarinSemanticsHolds.TamarinTests.SapicRIssue708Proofs

theorem TamarinProofs.Distribution.examples.regression.trace.issue708.OldThenNew.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.test_state.deep _root_.test_state.OldThenNew.deep :=
  _root_.test_state.OldThenNew.holds
