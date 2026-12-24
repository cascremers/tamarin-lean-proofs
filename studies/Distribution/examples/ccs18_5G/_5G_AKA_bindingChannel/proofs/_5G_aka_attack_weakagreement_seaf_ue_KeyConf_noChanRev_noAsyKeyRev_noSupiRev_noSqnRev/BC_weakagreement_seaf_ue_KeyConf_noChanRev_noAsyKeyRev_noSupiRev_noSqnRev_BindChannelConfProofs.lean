import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.BC_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev_HonestKeyConfProofs
import Distribution.examples.ccs18_5G.Shared.AkaBindChannel

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsBindChannel "standard"

theorem refute_weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev : ¬ weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev := by
  intro valid
  have holds := (semantics_iff weakagreement_seaf_ue_KeyConf_noKeyRev_noAsyKeyRev_noSupiRev_noSqnRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sSeafChannel13 rSeafChannel13 linearSeafChannel13 restrictionsSeafChannel13
  exact TamarinDyLean.ev_false (actionAt_iff sSeafChannel13) (by native_decide) holds

end «5G_aka».Replay
