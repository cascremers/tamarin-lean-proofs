import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a4b3.ReplayModel
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_a4b3.GjmA4b3SanityA4B3Proofs

set_option tamarin.corpusLemmas true

namespace GJMLocks.Replay
open DY Tamarin

/-- At this prefix of the honest direct exchange both predicate checks have
discharged their progress obligations. B has started but has yet to finish. -/
theorem timelinessB_refutation : ¬ timelinessB := by
  intro valid
  have linearPrefix : Linear TamarinDyLean.DFact s25 := linear_of_nodup s25 (by native_decide)
  have admissible : theoryData.restrictionsHold s25 :=
    TamarinDyLean.Replay.restrictions _ _ (by native_decide)
  have holds := (semantics_iff timelinessB.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid s25 r25 linearPrefix admissible
  exact TamarinDyLean.ev_false (actionAt_iff s25) (by native_decide) holds

end GJMLocks.Replay
