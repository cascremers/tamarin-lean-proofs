import External.usenix23_spdm_preshared_psk_auth.preshared_psk_auth.Variants.Auth_Sanity_Secrecy.RKETranscriptType
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_psk_auth.RKETranscriptType` of `corpus-large/usenix23-spdm-preshared-psk-auth/preshared_psk_auth+Auth+Sanity+Secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_preshared_psk_auth.preshared_psk_auth_Auth_Sanity_Secrecy.RKETranscriptType.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_psk_auth.deep _root_.spdm_psk_auth.RKETranscriptType.deep :=
  spdm_psk_auth.RKETranscriptType.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_preshared_psk_auth.preshared_psk_auth_Auth_Sanity_Secrecy.RKETranscriptType.holds via spdm_psk_auth.RKETranscriptType.proof
