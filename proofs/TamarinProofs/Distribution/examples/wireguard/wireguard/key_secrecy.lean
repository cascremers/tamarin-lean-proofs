import Distribution.examples.wireguard.wireguard.WireguardSecrecyProofs
import Generated.Correspondence.Distribution.examples.wireguard.wireguard.SecrecyTheory
import TamarinDyLean.SemanticsHolds

/-- `WireGuard.key_secrecy` of `examples/wireguard/wireguard.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wireguard.wireguard.key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WireGuard.deep _root_.WireGuard.key_secrecy.deep :=
  WireGuard.key_secrecy.semantics_iff.2 WireGuard.key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wireguard.wireguard.key_secrecy.holds via WireGuard.key_secrecy_proof
