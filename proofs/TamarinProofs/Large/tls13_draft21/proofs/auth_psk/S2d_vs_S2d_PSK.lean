import TamarinSemanticsHolds.CorpusLarge.Tls13Draft21.AuthPskProofs

theorem TamarinProofs.Large.tls13_draft21.proofs.auth_psk.S2d_vs_S2d_PSK.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secret_helpers.deep _root_.TLS_13_secret_helpers.S2d_vs_S2d_PSK.deep :=
  _root_.TLS_13_secret_helpers.S2d_vs_S2d_PSK.holds
