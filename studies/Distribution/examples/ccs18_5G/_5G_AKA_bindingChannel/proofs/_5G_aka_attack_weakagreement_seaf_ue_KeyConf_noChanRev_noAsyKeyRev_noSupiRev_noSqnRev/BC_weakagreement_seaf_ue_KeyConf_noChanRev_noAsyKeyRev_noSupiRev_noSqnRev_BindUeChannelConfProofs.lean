import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.BC_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev_HonestKeyConfProofs
import Distribution.examples.ccs18_5G.Shared.AkaBindUeChannel

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsBindUeChannel "standard"

theorem refute_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev : ¬ weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev := by
  intro valid
  have holds := (semantics_iff weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sUeChan5 rUeChan5 linearUeChan5 restrictionsUeChan5
  exact TamarinDyLean.ev_false (actionAt_iff sUeChan5) (by native_decide) holds

end «5G_aka».Replay
