import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_xor_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import TamarinDyLean.Replay.Semantics
import Distribution.examples.ccs18_5G.Shared.AkaTrace

#tamarin_dylean «5G_aka».deep as «5G_aka».Replay
namespace «5G_aka».Replay
open DY Tamarin

#aka_ac_trace NUeKseaf xorr

#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s20 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev_semantics :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV theoryData secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.deep := by
  intro valid
  have holds := (semantics_iff secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1
    valid s20 reachable linear restrictions_hold
  exact TamarinDyLean.ev_false (actionAt_iff s20) (by native_decide) holds

theorem secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev_refutation : ¬ secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev :=
  fun valid => secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev_semantics (secrecy_ue_kseaf_noChanRev_noSupiRev_noSqnRev_noAsyKeyRev.semantics_iff.2 valid)

end «5G_aka».Replay
