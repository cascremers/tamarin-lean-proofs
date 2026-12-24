import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAHonestProofs

namespace «5G_aka».Replay
open DY Tamarin

-- Stop at the commit event. The matching event later in the full execution
-- cannot witness agreement on this reachable prefix.
theorem linear_20 : Linear TamarinDyLean.DFact s20 :=
  linear_of_nodup s20 (by native_decide)

theorem restrictions_20 : theoryData.restrictionsHold s20 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem refute_noninjectiveagreement_hss_seaf_supi_noRev : ¬ noninjectiveagreement_hss_seaf_supi_noRev := by
  intro valid
  have holds := (semantics_iff noninjectiveagreement_hss_seaf_supi_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (noninjectiveagreement_hss_seaf_supi_noRev.semantics_iff.2 valid) s20 r20 linear_20 restrictions_20
  exact TamarinDyLean.ev_false (actionAt_iff s20) (by native_decide) holds

end «5G_aka».Replay
