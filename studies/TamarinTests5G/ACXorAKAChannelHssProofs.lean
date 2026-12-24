import TamarinSemanticsHolds.Theory.TamarinTests5G.ACXorAKA
import TamarinTests5G.ACXorAKAHonestProofs
import TamarinTests5G.AkaChannel

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsChannel "xorr"

theorem refute_secrecy_hss_kseaf_noKeyRev_noSupiRev_noSqnRev_noAsyKeyRev : ¬ secrecy_hss_kseaf_noKeyRev_noSupiRev_noSqnRev_noAsyKeyRev := by
  intro valid
  have holds := (semantics_iff secrecy_hss_kseaf_noKeyRev_noSupiRev_noSqnRev_noAsyKeyRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (secrecy_hss_kseaf_noKeyRev_noSupiRev_noSqnRev_noAsyKeyRev.semantics_iff.2 valid) sChannel16 rChannel16 linearChannel16 restrictionsChannel16
  exact TamarinDyLean.ev_false (actionAt_iff sChannel16) (by native_decide) holds

end «5G_aka».Replay
