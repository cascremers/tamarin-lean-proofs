import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Theory
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.WideMouthedFrogLoweInvariant

open DY Tamarin

namespace WmFrogLowe
open Authentication

theorem agreement_A_proof : agreement_A := by
  intro tr hr _ _ A B t i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariantP rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  exact prior (Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem)

end WmFrogLowe
