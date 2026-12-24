import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAHonestProofs
import Distribution.examples.ccs18_5G.Shared.AkaHssOnly

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsHssOnly "add"

theorem refute_weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev : ¬ weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev := by
  intro valid
  have holds := (semantics_iff weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.semantics_iff.2 valid) sBack8 rBack8 linearBack8 restrictionsBack8
  exact TamarinDyLean.ev_false (actionAt_iff sBack8) (by native_decide) holds

end «5G_aka».Replay
