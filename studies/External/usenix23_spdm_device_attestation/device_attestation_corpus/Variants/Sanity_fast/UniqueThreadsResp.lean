import External.usenix23_spdm_device_attestation.device_attestation_corpus.Variants.Sanity_fast.Theory
import TamarinDyLean.Replay.Kernel

theorem initphase_device_attestation.UniqueThreadsResp.proof : initphase_device_attestation.UniqueThreadsResp := by
  intro tr admissible
  apply admissible.2 initphase_device_attestation.ResUniqueThreadsResp.deep
  exact List.getElem_mem (l := initphase_device_attestation.deep.restrictions) (n := 7) (by decide)

#tamarin_check_axioms initphase_device_attestation.UniqueThreadsResp.proof
