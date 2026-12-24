import Generated.SemanticResults.Distribution.examples.wireguard.wireguard.WireguardSecrecyProofs

theorem TamarinProofs.Distribution.examples.wireguard.wireguard.key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WireGuard.deep _root_.WireGuard.key_secrecy.deep :=
  _root_.WireGuard.key_secrecy.holds
