import External.usenix23_spdm_key_exchange_auth.key_exchange_auth.Variants.Auth_Sanity_Secrecy_fast.Theory
import TamarinDyLean.Replay.Kernel

theorem spdm_kex.UniqueThreadsInit.proof : spdm_kex.UniqueThreadsInit := by
  intro tr admissible
  apply admissible.2 spdm_kex.ResUniqueThreadsInit.deep
  exact List.getElem_mem (l := spdm_kex.deep.restrictions) (n := 3) (by decide)

#tamarin_check_axioms spdm_kex.UniqueThreadsInit.proof
