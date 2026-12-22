import TamarinSemanticsHolds.CorpusLarge.Tls13Draft21.Lemmas1Proofs

theorem TamarinProofs.Large.tls13_draft21.proofs.lemmas_1.session_key_agreement.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.session_key_agreement.deep :=
  _root_.TLS_13_lemmas.session_key_agreement.fails
