import TamarinSemanticsHolds.TamarinReplay.examples.loops.Minimal_KeyRenegotiation.Secret_reachable

theorem TamarinProofs.Distribution.examples.loops.Minimal_KeyRenegotiation.Secret_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KeyRenegotiation_Minimal.deep _root_.KeyRenegotiation_Minimal.Secret_reachable.deep :=
  _root_.KeyRenegotiation_Minimal.Secret_reachable.holds
