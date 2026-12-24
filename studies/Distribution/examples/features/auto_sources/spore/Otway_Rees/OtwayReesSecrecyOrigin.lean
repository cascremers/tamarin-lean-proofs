import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesInvariant

open DY Tamarin

namespace OtwayChecked

theorem confidential : Secrecy := by
  intro tr hr _ _ ⟨A,B,k,i,hi,⟨j,hj⟩,hnoB,hnoA⟩
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariantU rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have key : safeKey A B k (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  have honest : ¬ (owners A B).IsCorrupt trP.erase := fun h => h.elim hnoA hnoB
  rcases key with auth | hc
  · obtain ⟨rj,loggedK,memK⟩ := hj
    have pub : k.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv loggedK _ memK
    have known := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le trP j) pub
    have label := Bytes.label.mono k _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant _ _ auth.1)
    exact honest (auth.2 ▸ label.symm ▸ corrupt_of_canFlow known.2)
  · exact honest ((owners A B).isCorrupt_mono _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hc)

end OtwayChecked
