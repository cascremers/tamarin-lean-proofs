import TamarinSemanticsHolds.CorpusLarge.Tls13Draft21.SessionKeyAgreementProofs

theorem TamarinProofs.Large.tls13_draft21.proofs.session_key_agreement.S3_vs_S3_cert.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.S3_vs_S3_cert.deep :=
  _root_.TLS_13_lemmas.S3_vs_S3_cert.holds
