import Generated.SemanticResults.Distribution.examples.classic.NSPK3.Replay.nonce_secrecy

theorem TamarinProofs.Distribution.examples.classic.NSPK3.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3.deep _root_.NSPK3.nonce_secrecy.deep :=
  _root_.NSPK3.nonce_secrecy.fails
