import TamarinSemanticsHolds.CorpusLarge.Tls13Draft10.pk_origin

theorem TamarinProofs.Large.tls13_draft10.proof_partial_mutual_secrets.pk_origin.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TLS_13_secrets.deep _root_.TLS_13_secrets.pk_origin.deep :=
  _root_.TLS_13_secrets.pk_origin.holds
