import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a2b2.ReplayModel
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmA1b1FullfairnessASteps

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin
set_option maxRecDepth 8192

-- A sends sign(1, sk(A)) after checkpcs discharges its progress obligation and stops without ContractA; B finishes and Judge accepts.
#replay_GjmA1b1FullfairnessASteps

#tamarin_model_correspondence

theorem fullfairnessA_refutation : ¬ fullfairnessA := by
  intro h
  have linear : Linear TamarinDyLean.DFact s38 := linear_of_nodup s38 (by native_decide)
  have admissible : theoryData.restrictionsHold s38 :=
    TamarinDyLean.Replay.restrictions _ _ (by native_decide)
  exact TamarinDyLean.ev_false (actionAt_iff s38) (by native_decide)
    (((semantics_iff GJMLocks.fullfairnessA.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s38 r38 linear admissible)

end GJMLocks.Replay
