import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.NC_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev_AltNameProofs

namespace «5G_aka».Replay
open DY Tamarin

theorem refute_noninjectiveagreement_ue_hss_kseaf_noRev : ¬ noninjectiveagreement_ue_hss_kseaf_noRev := by
  intro valid
  have holds := (semantics_iff noninjectiveagreement_ue_hss_kseaf_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sAlt15 rAlt15 linearAlt restrictionsAlt
  exact TamarinDyLean.ev_false (actionAt_iff sAlt15) (by native_decide) holds

end «5G_aka».Replay
