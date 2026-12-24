import Distribution.examples.wireguard.wireguard.WireguardProofs
import Distribution.examples.wireguard.wireguard.Correspondence.Wireguard
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WireGuard.session_uniqueness` of `examples/wireguard/wireguard.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wireguard.wireguard.session_uniqueness.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WireGuard.deep _root_.WireGuard.session_uniqueness.deep :=
  WireGuard.session_uniqueness.semantics_iff.2 WireGuard.session_uniqueness_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wireguard.wireguard.session_uniqueness.holds via WireGuard.session_uniqueness_proof
