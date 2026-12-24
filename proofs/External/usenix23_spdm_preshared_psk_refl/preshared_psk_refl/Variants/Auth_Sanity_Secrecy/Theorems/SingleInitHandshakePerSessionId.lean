import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.SingleInitHandshakePerSessionId
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_psk_refl.SingleInitHandshakePerSessionId` of `corpus-large/usenix23-spdm-preshared-psk-refl/preshared_psk_refl+Auth+Sanity+Secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_preshared_psk_refl.preshared_psk_refl_Auth_Sanity_Secrecy.SingleInitHandshakePerSessionId.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_psk_refl.deep _root_.spdm_psk_refl.SingleInitHandshakePerSessionId.deep :=
  spdm_psk_refl.SingleInitHandshakePerSessionId.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_preshared_psk_refl.preshared_psk_refl_Auth_Sanity_Secrecy.SingleInitHandshakePerSessionId.holds via spdm_psk_refl.SingleInitHandshakePerSessionId.proof
