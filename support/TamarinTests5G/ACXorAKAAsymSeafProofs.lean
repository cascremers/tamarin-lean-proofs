import TamarinSemanticsHolds.Theory.TamarinTests5G.ACXorAKA
import TamarinTests5G.ACXorAKAAsymHssProofs

namespace «5G_aka».Replay
open DY Tamarin

theorem refute_secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev : ¬ secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev := by
  intro valid
  have holds := (semantics_iff secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (secrecy_seaf_supi_noChanRevAtAll_noSupiRev_noKeyRev_noSqnRev.semantics_iff.2 valid) sSupi2 rSupi2 linearSupi2 restrictionsSupi2
  exact TamarinDyLean.ev_false (actionAt_iff sSupi2) (by native_decide) holds

end «5G_aka».Replay
