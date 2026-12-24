import Generated.SemanticResults.Distribution.examples.regression.trace.soundness_sapic_progress_let.Replay.recv_pair

theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_progress_let.recv_pair.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicProgressLet.deep _root_.SoundnessSapicProgressLet.recv_pair.deep :=
  _root_.SoundnessSapicProgressLet.recv_pair.fails
