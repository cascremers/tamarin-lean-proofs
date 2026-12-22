import TamarinSemanticsHolds.CorpusLarge.Tls13Draft21.SessionKeyAgreementProofs

theorem TamarinProofs.Large.tls13_draft21.proofs.session_key_agreement.S1_PSK_vs_S1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.S1_PSK_vs_S1.deep :=
  _root_.TLS_13_lemmas.S1_PSK_vs_S1.holds
