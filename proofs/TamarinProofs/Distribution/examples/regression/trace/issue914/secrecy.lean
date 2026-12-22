import TamarinSemanticsHolds.TamarinReplay.examples.regression.trace.issue914.secrecy

theorem TamarinProofs.Distribution.examples.regression.trace.issue914.secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Issue914.deep _root_.Issue914.secrecy.deep :=
  _root_.Issue914.secrecy.fails
