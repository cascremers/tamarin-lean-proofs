import TamarinSemanticsHolds.Theory.TamarinTests5G.ACAKA
import TamarinTests5G.ACAKAHonestProofs
import TamarinTests5G.AkaSuffix

namespace «5G_aka».Replay
open DY Tamarin

run_cmd AkaSuffix.checkSteps AkaSuffix.alternateName "add"

theorem refute_noninjectiveagreement_ue_hss_snname_noRev : ¬ noninjectiveagreement_ue_hss_snname_noRev := by
  intro valid
  have holds := (semantics_iff noninjectiveagreement_ue_hss_snname_noRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    (noninjectiveagreement_ue_hss_snname_noRev.semantics_iff.2 valid) sAlt15 rAlt15 linearAlt restrictionsAlt
  exact TamarinDyLean.ev_false (actionAt_iff sAlt15) (by native_decide) holds

end «5G_aka».Replay
