import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.ReplayModel
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmFakepcsFullfairnessBSteps

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin
set_option maxRecDepth 8192

-- Corrupted A triggers the fakepcs initiator-resolve rule that outputs pcs(sign(..., sk(B))).
#replay_GjmFakepcsFullfairnessB

#tamarin_model_correspondence

theorem fullfairnessB_refutation : ¬ fullfairnessB := by
  intro h
  have linear : Linear TamarinDyLean.DFact s42 := linear_of_nodup s42 (by native_decide)
  have admissible : theoryData.restrictionsHold s42 :=
    TamarinDyLean.Replay.restrictions _ _ (by native_decide)
  exact TamarinDyLean.ev_false (actionAt_iff s42) (by native_decide)
    (((semantics_iff GJMLocks.fullfairnessB.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s42 r42 linear admissible)

end GJMLocks.Replay
