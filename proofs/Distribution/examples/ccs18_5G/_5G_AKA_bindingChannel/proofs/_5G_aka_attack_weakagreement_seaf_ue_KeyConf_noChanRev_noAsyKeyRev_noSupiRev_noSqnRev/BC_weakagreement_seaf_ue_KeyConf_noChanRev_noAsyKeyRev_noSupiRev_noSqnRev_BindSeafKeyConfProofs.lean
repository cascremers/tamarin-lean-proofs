import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.ReplayModel
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.BC_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev_HonestKeyConfProofs
import Distribution.examples.ccs18_5G.Shared.AkaBindSeafKey

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsBindSeafKey "standard"

theorem refute_weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev : ¬ weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev := by
  intro valid
  have holds := (semantics_iff weakagreement_seaf_ue_KeyConf_noChanRev_noAsyKeyRev_noSupiRev_noSqnRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid sSeafKey11 rSeafKey11 linearSeafKey11 restrictionsSeafKey11
  exact TamarinDyLean.ev_false (actionAt_iff sSeafKey11) (by native_decide) holds

end «5G_aka».Replay
