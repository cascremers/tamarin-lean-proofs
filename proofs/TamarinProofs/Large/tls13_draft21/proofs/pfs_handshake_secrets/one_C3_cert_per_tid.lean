import TamarinSemanticsHolds.CorpusLarge.Tls13Draft21.PfsHandshakeSecretsProofs

theorem TamarinProofs.Large.tls13_draft21.proofs.pfs_handshake_secrets.one_C3_cert_per_tid.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.one_C3_cert_per_tid.deep :=
  _root_.TLS_13_secret_helpers.one_C3_cert_per_tid.holds
