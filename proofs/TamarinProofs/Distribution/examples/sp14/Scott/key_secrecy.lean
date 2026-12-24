import Generated.SemanticResults.Distribution.examples.sp14.Scott.Replay.key_secrecy

theorem TamarinProofs.Distribution.examples.sp14.Scott.key_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scott.deep _root_.Scott.key_secrecy.deep :=
  _root_.Scott.key_secrecy.fails
