import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAHonestProofs
import Distribution.examples.ccs18_5G.Shared.AkaSeafKey

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsSeafKey "add"

theorem refute_weakagreement_seaf_ue_KeyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev : ¬ weakagreement_seaf_ue_KeyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := by
  intro valid
  have holds := (semantics_iff weakagreement_seaf_ue_KeyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (weakagreement_seaf_ue_KeyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.semantics_iff.2 valid) sSeafKey11 rSeafKey11 linearSeafKey11 restrictionsSeafKey11
  exact TamarinDyLean.ev_false (actionAt_iff sSeafKey11) (by native_decide) holds

end «5G_aka».Replay
