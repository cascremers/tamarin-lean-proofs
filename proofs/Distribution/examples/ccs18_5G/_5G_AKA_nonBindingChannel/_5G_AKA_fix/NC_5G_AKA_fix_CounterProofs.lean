import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.ReplayModel
import Distribution.examples.ccs18_5G.Shared.CounterOrder

namespace «5G_aka_fix»

theorem sqn_ue_nodecrease_proof : sqn_ue_nodecrease := by
  aka_counter_order «5G_aka_fix».deep

#tamarin_check_axioms sqn_ue_nodecrease_proof
end «5G_aka_fix»
