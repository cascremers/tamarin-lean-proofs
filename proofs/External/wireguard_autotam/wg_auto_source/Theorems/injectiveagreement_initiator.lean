import External.wireguard_autotam.wg_auto_source.injectiveagreement_initiator
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Wireguard.injectiveagreement_initiator` of `corpus-large/wireguard-autotam/wg_auto_source.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.wireguard_autotam.wg_auto_source.injectiveagreement_initiator.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Wireguard.deep _root_.Wireguard.injectiveagreement_initiator.deep :=
  Wireguard.injectiveagreement_initiator.proof
#semantics_holds_axioms TamarinProofs.Large.wireguard_autotam.wg_auto_source.injectiveagreement_initiator.holds via Wireguard.injectiveagreement_initiator.proof
