import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog.WideMouthedFrogInvariant

open DY Tamarin

namespace FrogChecked

theorem matched_S : agreement_S := by
  intro tr hr _ _ A B t i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  exact prior (Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem)

end FrogChecked
