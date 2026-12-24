import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAHonestProofs
import Distribution.examples.ccs18_5G.Shared.AkaOtherNetwork

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsOtherNetwork "add"

theorem refute_cleanAttack_secrecy_hss_supi_noRev : ¬ cleanAttack_secrecy_hss_supi_noRev := by
  intro valid
  have holds := (semantics_iff cleanAttack_secrecy_hss_supi_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (cleanAttack_secrecy_hss_supi_noRev.semantics_iff.2 valid) sOther21 rOther21 linearOther21 restrictionsOther21
  exact TamarinDyLean.ev_false (actionAt_iff sOther21) (by native_decide) holds

end «5G_aka».Replay
