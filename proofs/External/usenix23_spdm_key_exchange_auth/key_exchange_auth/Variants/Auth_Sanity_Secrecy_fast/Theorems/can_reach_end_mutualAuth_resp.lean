import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.can_reach_end_mutualAuth_resp
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_kex.can_reach_end_mutualAuth_resp` of `corpus-large/usenix23-spdm-key-exchange-auth/key_exchange_auth+Auth+Sanity+Secrecy+fast.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth.key_exchange_auth_Auth_Sanity_Secrecy_fast.can_reach_end_mutualAuth_resp.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex.deep _root_.spdm_kex.can_reach_end_mutualAuth_resp.deep :=
  spdm_kex.can_reach_end_mutualAuth_resp.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_key_exchange_auth.key_exchange_auth_Auth_Sanity_Secrecy_fast.can_reach_end_mutualAuth_resp.holds via spdm_kex.can_reach_end_mutualAuth_resp.proof
