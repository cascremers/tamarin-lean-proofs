import CorpusLarge.Usenix23SpdmKeyExchangeAuth.Theory
import TamarinDyLean.Replay.Kernel

theorem spdm_kex.UniqueThreadsInit.proof : spdm_kex.UniqueThreadsInit := by
  intro tr admissible
  apply admissible.2 spdm_kex.ResUniqueThreadsInit.deep
  exact List.getElem_mem (l := spdm_kex.deep.restrictions) (n := 3) (by decide)

#tamarin_check_axioms spdm_kex.UniqueThreadsInit.proof
