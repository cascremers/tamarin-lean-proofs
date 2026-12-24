import Generated.SemanticResults.External.tls13_draft21.proofs.lemmas_2.Proofs

theorem TamarinProofs.Large.tls13_draft21.proofs.lemmas_2.session_key_agreement.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.session_key_agreement.deep :=
  _root_.TLS_13_lemmas.session_key_agreement.fails
