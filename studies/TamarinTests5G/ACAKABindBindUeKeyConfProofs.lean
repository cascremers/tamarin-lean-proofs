import TamarinSemanticsHolds.Theory.TamarinTests5G.ACAKABind
import TamarinTests5G.ACAKABindHonestProofs
import TamarinTests5G.AkaBindUeKey

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.stepsBindUeKey "add"

theorem refute_weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev : ¬ weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev := by
  intro valid
  have holds := (semantics_iff weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (weakagreement_ue_seaf_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.semantics_iff.2 valid) sUeKey3 rUeKey3 linearUeKey3 restrictionsUeKey3
  exact TamarinDyLean.ev_false (actionAt_iff sUeKey3) (by native_decide) holds

end «5G_aka».Replay
