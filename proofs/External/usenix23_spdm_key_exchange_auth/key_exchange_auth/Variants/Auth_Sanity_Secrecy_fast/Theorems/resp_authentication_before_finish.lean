import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.resp_authentication_before_finish
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_kex.resp_authentication_before_finish` of `corpus-large/usenix23-spdm-key-exchange-auth/key_exchange_auth+Auth+Sanity+Secrecy+fast.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth.key_exchange_auth_Auth_Sanity_Secrecy_fast.resp_authentication_before_finish.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex.deep _root_.spdm_kex.resp_authentication_before_finish.deep :=
  spdm_kex.resp_authentication_before_finish.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_key_exchange_auth.key_exchange_auth_Auth_Sanity_Secrecy_fast.resp_authentication_before_finish.holds via spdm_kex.resp_authentication_before_finish.proof
