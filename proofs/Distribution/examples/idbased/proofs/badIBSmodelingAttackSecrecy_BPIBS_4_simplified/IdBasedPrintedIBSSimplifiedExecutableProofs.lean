import Distribution.examples.idbased.proofs.badIBSmodelingAttackSecrecy_BPIBS_4_simplified.Theory
import TamarinDyLean.Replay.Semantics
import Distribution.examples.idbased.proofs.badIBSmodelingAttackSecrecy_BPIBS_4_simplified.IdBasedIBSSimplifiedSteps

set_option tamarin.corpusLemmas true

#tamarin_dylean BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.deep as BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.Replay
namespace BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.Replay
open DY Tamarin

#replay_IdBasedIBSSimplified

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s9 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem executability_lemma_proof : executability_lemma := by
  apply (semantics_iff executability_lemma.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s9, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s9) (by native_decide)⟩

end BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002.Replay
