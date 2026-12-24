import External.wireguard_autotam.wg_auto_source.weaksecrecy_initiator_recv
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Wireguard.weaksecrecy_initiator_recv` of `corpus-large/wireguard-autotam/wg_auto_source.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.wireguard_autotam.wg_auto_source.weaksecrecy_initiator_recv.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Wireguard.deep _root_.Wireguard.weaksecrecy_initiator_recv.deep :=
  Wireguard.weaksecrecy_initiator_recv.proof
#semantics_holds_axioms TamarinProofs.Large.wireguard_autotam.wg_auto_source.weaksecrecy_initiator_recv.holds via Wireguard.weaksecrecy_initiator_recv.proof
