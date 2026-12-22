import TamarinSemanticsHolds.TamarinTests.SapicRStateDeleteProofs

theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_delete.deleted_unreachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateDelete.deep _root_.SoundnessSapicStateDelete.deleted_unreachable.deep :=
  _root_.SoundnessSapicStateDelete.deleted_unreachable.holds
