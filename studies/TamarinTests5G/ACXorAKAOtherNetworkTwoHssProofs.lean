import TamarinSemanticsHolds.Theory.TamarinTests5G.ACXorAKA
import TamarinTests5G.ACXorAKAHonestProofs
import TamarinTests5G.AkaOtherNetwork

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsOtherNetwork "xorr"

theorem refute_cleanAttack_secrecy_hss_supi_noRev : ¬ cleanAttack_secrecy_hss_supi_noRev := by
  intro valid
  have holds := (semantics_iff cleanAttack_secrecy_hss_supi_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (cleanAttack_secrecy_hss_supi_noRev.semantics_iff.2 valid) sOther21 rOther21 linearOther21 restrictionsOther21
  exact TamarinDyLean.ev_false (actionAt_iff sOther21) (by native_decide) holds

end «5G_aka».Replay
