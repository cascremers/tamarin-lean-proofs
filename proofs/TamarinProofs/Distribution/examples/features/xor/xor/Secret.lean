import Generated.SemanticResults.Distribution.examples.features.xor.xor.Replay.Secret

theorem TamarinProofs.Distribution.examples.features.xor.xor.Secret.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.XorTest.deep _root_.XorTest.Secret.deep :=
  _root_.XorTest.Secret.fails
