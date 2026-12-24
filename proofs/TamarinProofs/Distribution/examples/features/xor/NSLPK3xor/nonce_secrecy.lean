import Generated.SemanticResults.Distribution.examples.features.xor.NSLPK3xor.Replay.nonce_secrecy

theorem TamarinProofs.Distribution.examples.features.xor.NSLPK3xor.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3XOR.deep _root_.NSLPK3XOR.nonce_secrecy.deep :=
  _root_.NSLPK3XOR.nonce_secrecy.fails
