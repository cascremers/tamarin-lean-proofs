import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.MeasurementAuth
import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.RespOptionLoopBreaker

namespace initphase_device_attestation.Aliveness

theorem proof : initphase_device_attestation.Aliveness := by
  intro tr adm θ sorted tid ht a ha b hb ltk hk pk hp sig hs i j both
  obtain ⟨tidR,ok,t,sent,_⟩ := MeasurementAuth.proof tr adm θ sorted tid ht a ha b hb ltk hk pk hp sig hs i j both
  obtain ⟨_,_,_,reach⟩ := RespOptionLoopBreaker.proof tr adm θ sorted
  obtain ⟨u,vca,_⟩ := reach tidR ok b hb ltk hk sig hs t sent
  exact ⟨tidR,ok,u,vca⟩

#tamarin_check_axioms proof
end initphase_device_attestation.Aliveness
