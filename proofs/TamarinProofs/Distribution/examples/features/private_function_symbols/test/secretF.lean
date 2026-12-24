import Generated.SemanticResults.Distribution.examples.features.private_function_symbols.test.Replay.secretF

theorem TamarinProofs.Distribution.examples.features.private_function_symbols.test.secretF.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.privateFunctionTest.deep _root_.privateFunctionTest.secretF.deep :=
  _root_.privateFunctionTest.secretF.fails
