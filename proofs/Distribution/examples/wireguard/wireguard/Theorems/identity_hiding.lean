import Distribution.examples.wireguard.wireguard.WireguardSecrecyProofs
import Distribution.examples.wireguard.wireguard.Correspondence.SecrecyTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WireGuard.identity_hiding` of `examples/wireguard/wireguard.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wireguard.wireguard.identity_hiding.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WireGuard.deep _root_.WireGuard.identity_hiding.deep :=
  WireGuard.identity_hiding.semantics_iff.2 WireGuard.identity_hiding_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wireguard.wireguard.identity_hiding.holds via WireGuard.identity_hiding_proof
