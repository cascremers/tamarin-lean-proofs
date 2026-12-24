import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.SingleInitHandshakePerSessionId
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_kex.SingleInitHandshakePerSessionId` of `corpus-large/usenix23-spdm-key-exchange-auth/key_exchange_auth+Auth+Sanity+Secrecy+fast.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth.key_exchange_auth_Auth_Sanity_Secrecy_fast.SingleInitHandshakePerSessionId.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex.deep _root_.spdm_kex.SingleInitHandshakePerSessionId.deep :=
  spdm_kex.SingleInitHandshakePerSessionId.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_key_exchange_auth.key_exchange_auth_Auth_Sanity_Secrecy_fast.SingleInitHandshakePerSessionId.holds via spdm_kex.SingleInitHandshakePerSessionId.proof
