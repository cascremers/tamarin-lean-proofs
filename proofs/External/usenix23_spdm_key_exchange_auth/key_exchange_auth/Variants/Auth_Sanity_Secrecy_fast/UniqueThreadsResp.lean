import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Theory
import TamarinDyLean.Replay.Kernel

theorem spdm_kex.UniqueThreadsResp.proof : spdm_kex.UniqueThreadsResp := by
  intro tr admissible
  apply admissible.2 spdm_kex.ResUniqueThreadsResp.deep
  exact List.getElem_mem (l := spdm_kex.deep.restrictions) (n := 4) (by decide)

#tamarin_check_axioms spdm_kex.UniqueThreadsResp.proof
