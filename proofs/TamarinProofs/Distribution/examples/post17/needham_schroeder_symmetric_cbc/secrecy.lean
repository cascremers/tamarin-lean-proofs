import Generated.SemanticResults.Distribution.examples.post17.needham_schroeder_symmetric_cbc.Replay.secrecy

theorem TamarinProofs.Distribution.examples.post17.needham_schroeder_symmetric_cbc.secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nsscbc.deep _root_.nsscbc.secrecy.deep :=
  _root_.nsscbc.secrecy.fails
