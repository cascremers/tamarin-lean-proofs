import External.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth.Variants.Auth_Sanity_Secrecy.IVCATranscriptType
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_kex_unrestricted.IVCATranscriptType` of `corpus-large/usenix23-spdm-key-exchange-auth-unrestricted/key_exchange_auth+Auth+Sanity+Secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.IVCATranscriptType.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_kex_unrestricted.deep _root_.spdm_kex_unrestricted.IVCATranscriptType.deep :=
  spdm_kex_unrestricted.IVCATranscriptType.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_key_exchange_auth_unrestricted.key_exchange_auth_Auth_Sanity_Secrecy.IVCATranscriptType.holds via spdm_kex_unrestricted.IVCATranscriptType.proof
