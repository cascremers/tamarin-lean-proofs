import External.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth.Variants.Auth_Sanity_Secrecy.can_keyupdate_all
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_kex_unrestricted.can_keyupdate_all` of `corpus-large/usenix23-spdm-key-exchange-auth-unrestricted/key_exchange_auth+Auth+Sanity+Secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.can_keyupdate_all.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex_unrestricted.deep _root_.spdm_kex_unrestricted.can_keyupdate_all.deep :=
  spdm_kex_unrestricted.can_keyupdate_all.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.can_keyupdate_all.holds via spdm_kex_unrestricted.can_keyupdate_all.proof
