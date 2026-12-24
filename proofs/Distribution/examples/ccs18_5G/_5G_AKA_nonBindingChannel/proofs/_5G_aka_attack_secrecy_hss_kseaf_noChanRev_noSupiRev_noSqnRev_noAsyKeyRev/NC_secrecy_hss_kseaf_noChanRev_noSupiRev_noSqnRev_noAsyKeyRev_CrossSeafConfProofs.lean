import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_secrecy_hss_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_secrecy_hss_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.NC_secrecy_hss_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev_HonestKeyConfProofs
import Distribution.examples.ccs18_5G.Shared.AkaCross

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsCross "standard"

theorem refute_noninjectiveagreement_seaf_ue_kseaf_keyConf_noRev : ¬ noninjectiveagreement_seaf_ue_kseaf_keyConf_noRev := by
  intro valid
  have holds := (semantics_iff noninjectiveagreement_seaf_ue_kseaf_keyConf_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sCross22 rCross22 linearCross22 restrictionsCross22
  exact TamarinDyLean.ev_false (actionAt_iff sCross22) (by native_decide) holds

end «5G_aka».Replay
