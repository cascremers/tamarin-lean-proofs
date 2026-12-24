import External.wireguard_autotam.wg_auto_source.weaksecrecy_responder_send
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Wireguard.weaksecrecy_responder_send` of `corpus-large/wireguard-autotam/wg_auto_source.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.wireguard_autotam.wg_auto_source.weaksecrecy_responder_send.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Wireguard.deep _root_.Wireguard.weaksecrecy_responder_send.deep :=
  Wireguard.weaksecrecy_responder_send.proof
#semantics_holds_axioms TamarinProofs.Large.wireguard_autotam.wg_auto_source.weaksecrecy_responder_send.holds via Wireguard.weaksecrecy_responder_send.proof
