import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.NC_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev_HonestKeyConfProofs

namespace «5G_aka».Replay
open DY Tamarin

-- Stop at the commit event. The matching event later in the full execution
-- cannot witness agreement on this reachable prefix.
theorem linear_15 : Linear TamarinDyLean.DFact s15 :=
  linear_of_nodup s15 (by native_decide)

theorem restrictions_15 : theoryData.restrictionsHold s15 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem refute_weakagreement_ue_seaf_noRev : ¬ weakagreement_ue_seaf_noRev := by
  intro valid
  have holds := (semantics_iff weakagreement_ue_seaf_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid s15 r15 linear_15 restrictions_15
  exact TamarinDyLean.ev_false (actionAt_iff s15) (by native_decide) holds

end «5G_aka».Replay
