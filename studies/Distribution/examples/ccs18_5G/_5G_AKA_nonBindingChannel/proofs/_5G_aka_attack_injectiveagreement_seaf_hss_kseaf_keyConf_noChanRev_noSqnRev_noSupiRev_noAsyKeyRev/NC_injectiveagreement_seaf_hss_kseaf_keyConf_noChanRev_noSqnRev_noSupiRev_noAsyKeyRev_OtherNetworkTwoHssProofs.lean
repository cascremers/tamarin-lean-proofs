import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.NC_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev_HonestKeyConfProofs
import Distribution.examples.ccs18_5G.Shared.AkaOtherNetwork

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsOtherNetwork "standard"

theorem refute_cleanAttack_secrecy_hss_supi_noRev : ¬ cleanAttack_secrecy_hss_supi_noRev := by
  intro valid
  have holds := (semantics_iff cleanAttack_secrecy_hss_supi_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sOther21 rOther21 linearOther21 restrictionsOther21
  exact TamarinDyLean.ev_false (actionAt_iff sOther21) (by native_decide) holds

end «5G_aka».Replay
