import External.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth.Variants.Auth_Sanity_Secrecy.can_reach_ke_req_init
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_kex_unrestricted.can_reach_ke_req_init` of `corpus-large/usenix23-spdm-key-exchange-auth-unrestricted/key_exchange_auth+Auth+Sanity+Secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.can_reach_ke_req_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex_unrestricted.deep _root_.spdm_kex_unrestricted.can_reach_ke_req_init.deep :=
  spdm_kex_unrestricted.can_reach_ke_req_init.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.can_reach_ke_req_init.holds via spdm_kex_unrestricted.can_reach_ke_req_init.proof
