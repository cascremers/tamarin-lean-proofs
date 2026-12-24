import External.usenix23_spdm_preshared_psk_refl.preshared_psk_refl.Variants.Auth_Sanity_Secrecy.SingleRespHandshakePerSessionId
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_psk_refl.SingleRespHandshakePerSessionId` of `corpus-large/usenix23-spdm-preshared-psk-refl/preshared_psk_refl+Auth+Sanity+Secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_preshared_psk_refl.preshared_psk_refl_Auth_Sanity_Secrecy.SingleRespHandshakePerSessionId.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_psk_refl.deep _root_.spdm_psk_refl.SingleRespHandshakePerSessionId.deep :=
  spdm_psk_refl.SingleRespHandshakePerSessionId.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_preshared_psk_refl.preshared_psk_refl_Auth_Sanity_Secrecy.SingleRespHandshakePerSessionId.holds via spdm_psk_refl.SingleRespHandshakePerSessionId.proof
