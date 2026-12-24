import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.SecretLtk
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `initphase_device_attestation.SecretLtk` of `corpus-large/usenix23-spdm-device-attestation/device_attestation_corpus+Sanity+fast.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_device_attestation.device_attestation_corpus_Sanity_fast.SecretLtk.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.initphase_device_attestation.deep _root_.initphase_device_attestation.SecretLtk.deep :=
  initphase_device_attestation.SecretLtk.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_device_attestation.device_attestation_corpus_Sanity_fast.SecretLtk.holds via initphase_device_attestation.SecretLtk.proof
