import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_seaf_ue_KeyConf_noAsyKeyRev_noSupiRev_noSqnRev_noChanRev.ReplayModel
import Distribution.examples.ccs18_5G.Shared.CounterOrder

namespace «5G_aka»

theorem sqn_ue_nodecrease_proof : sqn_ue_nodecrease := by
  aka_counter_order «5G_aka».deep

#tamarin_check_axioms sqn_ue_nodecrease_proof
end «5G_aka»
