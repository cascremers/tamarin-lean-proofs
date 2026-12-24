import Distribution.examples.features.auto_sources.spore.Nssk.Theory
import Distribution.examples.features.auto_sources.spore.Nssk.NsskSessionInvariant

open DY Tamarin

namespace Nssk
open Authentication

theorem agreement_A_proof : agreement_A := by
  intro tr hr _ _ A B t i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  exact prior (Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem)

end Nssk
