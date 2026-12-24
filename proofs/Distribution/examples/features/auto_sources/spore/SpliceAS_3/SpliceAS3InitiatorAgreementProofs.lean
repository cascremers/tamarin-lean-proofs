import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Theory
import Distribution.examples.features.auto_sources.spore.SpliceAS_3.SpliceAS3NonceInvariant

open DY Tamarin
open Tamarin.Notation

namespace SpliceAS_3
open NonceSecurity

theorem agreement_A_proof : agreement_A := by
  intro tr hr _ _ A B t i hi
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have h := Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  change matched (Action.Running_B A B t) A B (trP.prefix i).erase at h
  rw [Trace.erase_prefix] at h
  rcases h with ⟨j,hj⟩ | ((⟨j,hj⟩ | ⟨j,hj⟩) | ⟨j,hj⟩)
  · exact .inl ⟨j,(actionAt_prefix hj).2,(actionAt_prefix hj).1⟩
  · exact .inr (.inl ⟨j,(actionAt_prefix hj).2⟩)
  · exact .inr (.inr (.inl ⟨j,(actionAt_prefix hj).2⟩))
  · exact .inr (.inr (.inr ⟨j,(actionAt_prefix hj).2⟩))

end SpliceAS_3
