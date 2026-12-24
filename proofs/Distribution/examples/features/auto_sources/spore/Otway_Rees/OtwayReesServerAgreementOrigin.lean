import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesInvariant

open DY Tamarin

namespace OtwayChecked

theorem matched_S : agreement_S := by
  intro tr hr _ _
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariantU rules rules_ok tr hr
  constructor <;> intro A B t i hi <;> obtain ⟨ri,logged,mem⟩ := hi
  all_goals exact prior (Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem)

end OtwayChecked
