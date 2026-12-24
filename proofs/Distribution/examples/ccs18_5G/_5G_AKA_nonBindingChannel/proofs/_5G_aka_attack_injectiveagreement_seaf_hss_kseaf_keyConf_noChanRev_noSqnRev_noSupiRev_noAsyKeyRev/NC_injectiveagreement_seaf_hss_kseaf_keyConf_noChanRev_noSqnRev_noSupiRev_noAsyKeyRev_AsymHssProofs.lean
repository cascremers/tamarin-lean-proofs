import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.NC_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev_HonestKeyConfProofs
import Distribution.examples.ccs18_5G.Shared.AkaAsym

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsAsym "standard"

theorem refute_secrecy_hss_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev : ¬ secrecy_hss_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev := by
  intro valid
  have holds := (semantics_iff secrecy_hss_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sSupi2 rSupi2 linearSupi2 restrictionsSupi2
  exact TamarinDyLean.ev_false (actionAt_iff sSupi2) (by native_decide) holds

end «5G_aka».Replay
