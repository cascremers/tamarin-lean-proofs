import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh_functional.Theory
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh_functional.AletheaDShHhFunctionalEligibility

open DY Tamarin
open Tamarin.Notation
namespace aletheaD_vot_ShHh_functional.FunctionalEligibility

theorem ballotsFromVoters_proof : ballotsFromVoters := by
  intro tr h _ hres S b i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, -, -, m, k, H, rfl, ⟨s, hs⟩, k', Hc, S', j, s', hc, hs'⟩ := act_inv hinv hi
  rw [Trace.erase_prefix] at hs hc hs'
  obtain rfl := pseud_unique h hres.1 (actionAt_prefix hs).2 (actionAt_prefix hs').2
  exact ⟨Hc, S', j, (actionAt_prefix hc).2⟩

end aletheaD_vot_ShHh_functional.FunctionalEligibility
