import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_injectiveagreement_seaf_hss_kseaf_keyConf_noChanRev_noSqnRev_noSupiRev_noAsyKeyRev.ReplayModel
import Distribution.examples.ccs18_5G.Shared.CounterOrder

namespace «5G_aka»

theorem sqn_ue_nodecrease_proof : sqn_ue_nodecrease := by
  aka_counter_order «5G_aka».deep

#tamarin_check_axioms sqn_ue_nodecrease_proof
end «5G_aka»
