import Generated.SemanticResults.External.bluetooth_ctkd.br_tg.Confidentiality

theorem TamarinProofs.Large.bluetooth_ctkd.br_tg.Confidentiality.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.br.deep _root_.br.Confidentiality.deep :=
  _root_.br.Confidentiality.fails
