import Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.Theory
import TamarinDyLean.Replay.Semantics
import Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.IdBasedPrintedIBS0Steps

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_1__BPIBS_1_ORACLE_auth_4004.deep as BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Replay
namespace BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Replay
open DY Tamarin

#replay_IdBasedPrintedIBS0

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s11 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_lemma_proof : executability_lemma := by
  apply (semantics_iff executability_lemma.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s11, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s11) (by native_decide)⟩

end BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Replay
