import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import TamarinDyLean.Replay.Semantics
import Distribution.examples.ccs18_5G.Shared.AkaTrace

#tamarin_dylean «5G_aka».deep as «5G_aka».Replay
namespace «5G_aka».Replay
open DY Tamarin

#aka_ac_trace NSeafHssKeyConf add

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s16 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem weakagreement_seaf_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev_semantics :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV theoryData weakagreement_seaf_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep := by
  intro valid
  have holds := (semantics_iff weakagreement_seaf_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid s16 reachable linear restrictions_hold
  exact TamarinDyLean.ev_false (actionAt_iff s16) (by native_decide) holds

theorem weakagreement_seaf_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev_refutation : ¬ weakagreement_seaf_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev :=
  fun valid => weakagreement_seaf_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev_semantics (weakagreement_seaf_hss_keyConf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.semantics_iff.2 valid)

end «5G_aka».Replay
