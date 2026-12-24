import External.wireguard_autotam.wg_auto_source.end_reachable_responder
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Wireguard.end_reachable_responder` of `corpus-large/wireguard-autotam/wg_auto_source.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.wireguard_autotam.wg_auto_source.end_reachable_responder.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Wireguard.deep _root_.Wireguard.end_reachable_responder.deep :=
  Wireguard.end_reachable_responder.proof
#semantics_holds_axioms TamarinProofs.Large.wireguard_autotam.wg_auto_source.end_reachable_responder.holds via Wireguard.end_reachable_responder.proof
