import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAAltNameProofs

namespace «5G_aka».Replay
open DY Tamarin

theorem refute_noninjectiveagreement_ue_hss_kseaf_noRev : ¬ noninjectiveagreement_ue_hss_kseaf_noRev := by
  intro valid
  have holds := (semantics_iff noninjectiveagreement_ue_hss_kseaf_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (noninjectiveagreement_ue_hss_kseaf_noRev.semantics_iff.2 valid) sAlt15 rAlt15 linearAlt restrictionsAlt
  exact TamarinDyLean.ev_false (actionAt_iff sAlt15) (by native_decide) holds

end «5G_aka».Replay
