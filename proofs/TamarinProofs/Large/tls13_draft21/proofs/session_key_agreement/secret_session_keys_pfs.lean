import Generated.SemanticResults.External.tls13_draft21.proofs.session_key_agreement.Proofs

theorem TamarinProofs.Large.tls13_draft21.proofs.session_key_agreement.secret_session_keys_pfs.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_lemmas.deep _root_.TLS_13_lemmas.secret_session_keys_pfs.deep :=
  _root_.TLS_13_lemmas.secret_session_keys_pfs.holds
