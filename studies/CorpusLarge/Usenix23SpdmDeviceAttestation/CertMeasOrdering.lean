import CorpusLarge.Usenix23SpdmDeviceAttestation.MeasureAfterCert
import CorpusLarge.Usenix23SpdmDeviceAttestation.ChallengeAfterCertificate

namespace initphase_device_attestation.CertMeasOrdering
theorem proof : initphase_device_attestation.CertMeasOrdering := by
  intro tr adm θ sorted
  exact ⟨MeasureAfterCert.proof tr adm θ sorted, ChallengeAfterCertificate.proof tr adm θ sorted⟩

#tamarin_check_axioms proof
end initphase_device_attestation.CertMeasOrdering
