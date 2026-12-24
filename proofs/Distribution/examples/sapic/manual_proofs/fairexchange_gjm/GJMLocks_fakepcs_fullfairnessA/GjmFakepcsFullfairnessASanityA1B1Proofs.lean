import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.ReplayModel
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmFakepcsA2b2SanityA1B1Steps

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin

-- The third party handles the abort first. Both parties receive the abort certificate.
#replay_GjmFakepcsA2b2SanityA1B1

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s46 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem sanity_a1b1_proof : sanity_a1b1 := by
  apply (semantics_iff sanity_a1b1.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s46, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s46) (by native_decide)⟩

end GJMLocks.Replay
