import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a3b3.ReplayModel
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmA1b1FullfairnessBSteps

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin
set_option maxRecDepth 8192

-- B sends pcs(2, sk(B)) after checkpcs discharges its progress obligation and stops without ContractB; A resolves with TTP and Judge accepts.
#replay_GjmA1b1FullfairnessBSteps

#tamarin_model_correspondence

theorem fullfairnessB_refutation : ¬ fullfairnessB := by
  intro h
  have linear : Linear TamarinDyLean.DFact s43 := linear_of_nodup s43 (by native_decide)
  have admissible : theoryData.restrictionsHold s43 :=
    TamarinDyLean.Replay.restrictions _ _ (by native_decide)
  exact TamarinDyLean.ev_false (actionAt_iff s43) (by native_decide)
    (((semantics_iff GJMLocks.fullfairnessB.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s43 r43 linear admissible)

end GJMLocks.Replay
