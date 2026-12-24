import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.NC_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev_HonestKeyConfProofs
import Distribution.examples.ccs18_5G.Shared.AkaHssOnly

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsHssOnly "standard"

theorem refute_weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev : ¬ weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev := by
  intro valid
  have holds := (semantics_iff weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sBack8 rBack8 linearBack8 restrictionsBack8
  exact TamarinDyLean.ev_false (actionAt_iff sBack8) (by native_decide) holds

end «5G_aka».Replay
