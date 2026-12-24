import TamarinSemanticsHolds.Theory.TamarinTests5G.ACXorAKA
import TamarinTests5G.ACXorAKAHonestProofs
import TamarinTests5G.AkaSym

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsSym "xorr"

theorem refute_secrecy_hss_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev : ¬ secrecy_hss_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev := by
  intro valid
  have holds := (semantics_iff secrecy_hss_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (secrecy_hss_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.semantics_iff.2 valid) sKey2 rKey2 linearKey2 restrictionsKey2
  exact TamarinDyLean.ev_false (actionAt_iff sKey2) (by native_decide) holds

end «5G_aka».Replay
