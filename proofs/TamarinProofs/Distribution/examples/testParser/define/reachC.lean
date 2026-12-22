import TamarinSemanticsHolds.TamarinTests.TestParserDefineProofs

theorem TamarinProofs.Distribution.examples.testParser.define.reachC.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.define.deep _root_.define.reachC.deep :=
  _root_.define.reachC.fails
