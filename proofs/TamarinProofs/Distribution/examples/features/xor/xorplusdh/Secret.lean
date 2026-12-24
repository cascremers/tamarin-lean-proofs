import Generated.SemanticResults.Distribution.examples.features.xor.xorplusdh.Replay.Secret

theorem TamarinProofs.Distribution.examples.features.xor.xorplusdh.Secret.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.XorPlusDHTest.deep _root_.XorPlusDHTest.Secret.deep :=
  _root_.XorPlusDHTest.Secret.fails
