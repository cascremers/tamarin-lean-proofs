import Distribution.examples.wireguard.wireguard.WireguardProofs
import Distribution.examples.wireguard.wireguard.Correspondence.Wireguard
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WireGuard.UKS_resistance` of `examples/wireguard/wireguard.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wireguard.wireguard.UKS_resistance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WireGuard.deep _root_.WireGuard.UKS_resistance.deep :=
  WireGuard.UKS_resistance.semantics_iff.2 WireGuard.UKS_resistance_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wireguard.wireguard.UKS_resistance.holds via WireGuard.UKS_resistance_proof
