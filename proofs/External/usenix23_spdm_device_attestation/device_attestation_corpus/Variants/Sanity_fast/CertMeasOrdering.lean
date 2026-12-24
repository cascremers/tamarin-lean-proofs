import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.MeasureAfterCert
import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.ChallengeAfterCertificate

namespace initphase_device_attestation.CertMeasOrdering
theorem proof : initphase_device_attestation.CertMeasOrdering := by
  intro tr adm θ sorted
  exact ⟨MeasureAfterCert.proof tr adm θ sorted, ChallengeAfterCertificate.proof tr adm θ sorted⟩

#tamarin_check_axioms proof
end initphase_device_attestation.CertMeasOrdering
