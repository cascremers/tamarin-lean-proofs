import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAHonestProofs
import Distribution.examples.ccs18_5G.Shared.AkaCross

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsCross "add"

theorem refute_noninjectiveagreement_seaf_ue_kseaf_keyConf_noRev : ¬ noninjectiveagreement_seaf_ue_kseaf_keyConf_noRev := by
  intro valid
  have holds := (semantics_iff noninjectiveagreement_seaf_ue_kseaf_keyConf_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (noninjectiveagreement_seaf_ue_kseaf_keyConf_noRev.semantics_iff.2 valid) sCross22 rCross22 linearCross22 restrictionsCross22
  exact TamarinDyLean.ev_false (actionAt_iff sCross22) (by native_decide) holds

end «5G_aka».Replay
