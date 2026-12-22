import TamarinSemanticsHolds.TamarinReplay.examples.wireguard.wireguard.exists_session

theorem TamarinProofs.Distribution.examples.wireguard.wireguard.exists_session.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WireGuard.deep _root_.WireGuard.exists_session.deep :=
  _root_.WireGuard.exists_session.holds
