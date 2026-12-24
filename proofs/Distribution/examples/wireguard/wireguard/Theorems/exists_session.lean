import Distribution.examples.wireguard.wireguard.Replay.exists_session
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WireGuard.exists_session` of `examples/wireguard/wireguard.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.wireguard.wireguard.exists_session.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WireGuard.deep _root_.WireGuard.exists_session.deep :=
  WireGuard.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.wireguard.wireguard.exists_session.holds via WireGuard.Replay.proof
