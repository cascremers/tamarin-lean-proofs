import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.ReplayModel
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmFakepcsA2b2SanityA3B3Steps

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin

-- B completes directly. A obtains the contract through the third party.
#replay_GjmFakepcsA2b2SanityA3B3

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s44 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem sanity_a3b3_proof : sanity_a3b3 := by
  apply (semantics_iff sanity_a3b3.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s44, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s44) (by native_decide)⟩

end GJMLocks.Replay
