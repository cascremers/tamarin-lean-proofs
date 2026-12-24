import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a1b1.ReplayModel
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmA1b1SanityA2B2Steps

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin

-- This export labels the EndA2 and EndB2 query sanity_a3b3.
-- The third party handles resolution first. Both parties obtain the contract.
#replay_GjmA1b1SanityA2B2

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s47 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem sanity_a3b3_proof : sanity_a3b3 := by
  apply (semantics_iff sanity_a3b3.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s47, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s47) (by native_decide)⟩

end GJMLocks.Replay
