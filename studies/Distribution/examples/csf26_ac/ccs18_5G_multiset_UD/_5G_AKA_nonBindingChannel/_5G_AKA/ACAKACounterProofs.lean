import Generated.Correspondence.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Theory
import Distribution.examples.ccs18_5G.Shared.CounterOrder

namespace «5G_aka»

theorem sqn_ue_nodecrease_semantics :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep sqn_ue_nodecrease.deep := by
  aka_counter_order «5G_aka».deep "add"

theorem sqn_ue_nodecrease_proof : sqn_ue_nodecrease :=
  sqn_ue_nodecrease.semantics_iff.1 sqn_ue_nodecrease_semantics

end «5G_aka»
