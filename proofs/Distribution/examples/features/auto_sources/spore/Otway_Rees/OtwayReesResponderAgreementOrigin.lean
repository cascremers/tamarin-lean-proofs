import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesInvariant

open DY Tamarin

namespace OtwayChecked

theorem matched_B : agreement_B := by
  intro tr hr _ _ A B t i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariantU rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  exact prior (Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem)

end OtwayChecked
