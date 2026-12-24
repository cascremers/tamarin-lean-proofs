import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.CertificateHistory

namespace initphase_device_attestation.MeasureAfterCert
theorem proof : initphase_device_attestation.MeasureAfterCert := by
  intro tr adm θ sorted tid _ a _ b _ pk built t seen
  exact CertificateHistory.prior "MeasurePk" (by decide +kernel) (by decide +kernel)
    adm θ sorted tid a b pk built (t := t) seen

#tamarin_check_axioms proof
end initphase_device_attestation.MeasureAfterCert
