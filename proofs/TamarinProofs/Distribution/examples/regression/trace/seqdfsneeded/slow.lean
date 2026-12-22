import TamarinSemanticsHolds.TamarinTests.BeyondSeqDfsNeededProofs

theorem TamarinProofs.Distribution.examples.regression.trace.seqdfsneeded.slow.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.seqdfsneeded.deep _root_.seqdfsneeded.slow.deep :=
  _root_.seqdfsneeded.slow.holds
