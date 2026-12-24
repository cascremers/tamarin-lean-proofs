import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G.Shared.AkaTrace

namespace «5G_aka».Replay
open DY Tamarin

#aka_trace NHonestKeyConf
#tamarin_model_correspondence

theorem restrictions_hold : theoryData.restrictionsHold s27 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem prove_executability_keyConf_honest : executability_keyConf_honest := by
  apply (semantics_iff executability_keyConf_honest.deep
    (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2
  exact ⟨s27, reachable, linear, restrictions_hold,
    TamarinDyLean.ev_true (actionAt_iff s27) (by native_decide)⟩

end «5G_aka».Replay
