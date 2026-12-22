import TamarinSemanticsHolds.CorpusLarge.Tls13Draft21.PfsHandshakeSecretsProofs

theorem TamarinProofs.Large.tls13_draft21.proofs.pfs_handshake_secrets.C2d_vs_C2d_PSK.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.C2d_vs_C2d_PSK.deep :=
  _root_.TLS_13_secret_helpers.C2d_vs_C2d_PSK.holds
