import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAHonestProofs
import Distribution.examples.ccs18_5G.Shared.AkaDouble

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsDouble "add"

theorem refute_cleanAttack_injectiveagreement_seaf_ue_supi_noRev : ¬ cleanAttack_injectiveagreement_seaf_ue_supi_noRev := by
  intro valid
  have holds := (semantics_iff cleanAttack_injectiveagreement_seaf_ue_supi_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (cleanAttack_injectiveagreement_seaf_ue_supi_noRev.semantics_iff.2 valid) sDouble24 rDouble24 linearDouble24 restrictionsDouble24
  exact TamarinDyLean.ev_false (actionAt_iff sDouble24) (by native_decide) holds

end «5G_aka».Replay
