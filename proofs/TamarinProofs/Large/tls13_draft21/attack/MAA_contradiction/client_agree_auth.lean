import Generated.SemanticResults.External.tls13_draft21.attack.MAA_contradiction.Proofs

theorem TamarinProofs.Large.tls13_draft21.attack.MAA_contradiction.client_agree_auth.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Mutual_Authentication_Agreement.deep _root_.Mutual_Authentication_Agreement.client_agree_auth.deep :=
  _root_.Mutual_Authentication_Agreement.client_agree_auth.fails
