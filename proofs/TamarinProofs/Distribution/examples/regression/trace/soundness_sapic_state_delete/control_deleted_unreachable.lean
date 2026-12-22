import TamarinSemanticsHolds.TamarinTests.SapicRStateDeleteProofs

theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_state_delete.control_deleted_unreachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicStateDelete.deep _root_.SoundnessSapicStateDelete.control_deleted_unreachable.deep :=
  _root_.SoundnessSapicStateDelete.control_deleted_unreachable.holds
