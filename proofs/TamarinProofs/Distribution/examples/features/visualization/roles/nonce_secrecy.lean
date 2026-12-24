import Generated.SemanticResults.Distribution.examples.features.visualization.roles.Replay.nonce_secrecy

theorem TamarinProofs.Distribution.examples.features.visualization.roles.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3_roles.deep _root_.NSPK3_roles.nonce_secrecy.deep :=
  _root_.NSPK3_roles.nonce_secrecy.fails
