import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiInvariant

open DY Tamarin

namespace WooLamChecked

theorem matched_B : agreement_B := by
  intro tr hr _ _ A B t i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  exact prior (Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem)

end WooLamChecked
