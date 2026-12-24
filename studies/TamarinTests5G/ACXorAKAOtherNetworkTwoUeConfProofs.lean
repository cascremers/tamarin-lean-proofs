import TamarinSemanticsHolds.Theory.TamarinTests5G.ACXorAKA
import TamarinTests5G.ACXorAKAOtherNetworkTwoHssProofs

namespace «5G_aka».Replay
open DY Tamarin

theorem refute_cleanAttack_secrecy_ue_supi_keyConf_noRev : ¬ cleanAttack_secrecy_ue_supi_keyConf_noRev := by
  intro valid
  have holds := (semantics_iff cleanAttack_secrecy_ue_supi_keyConf_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (cleanAttack_secrecy_ue_supi_keyConf_noRev.semantics_iff.2 valid) sOther21 rOther21 linearOther21 restrictionsOther21
  exact TamarinDyLean.ev_false (actionAt_iff sOther21) (by native_decide) holds

end «5G_aka».Replay
