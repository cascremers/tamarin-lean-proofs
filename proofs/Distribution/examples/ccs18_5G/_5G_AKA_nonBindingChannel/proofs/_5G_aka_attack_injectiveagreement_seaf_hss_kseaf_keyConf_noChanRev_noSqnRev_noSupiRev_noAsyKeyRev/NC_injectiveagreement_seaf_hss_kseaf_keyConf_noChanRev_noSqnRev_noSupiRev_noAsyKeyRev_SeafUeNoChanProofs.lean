import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G.Shared.AkaTrace

namespace «5G_aka».Replay
open DY Tamarin

#aka_trace NSeafUeNoChan
#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s40 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem refute_weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev : ¬ weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := by
  intro valid
  have holds := (semantics_iff weakagreement_seaf_ue_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 valid s40 reachable linear restrictions_hold
  exact TamarinDyLean.ev_false (actionAt_iff s40) (by native_decide) holds

end «5G_aka».Replay
