import Distribution.examples.features.auto_sources.spore.Nssk_amended.Theory
import Distribution.examples.features.auto_sources.spore.Nssk_amended.NsskAmendedSessionInvariant

open DY Tamarin

namespace Nssk_amended
open Authentication

theorem Secrecy_proof : Secrecy := by
  intro tr hr _ _ ⟨A,B,k,i,hi,⟨j,hj⟩,hnoB,hnoA⟩
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have key : accepted A B k (trP.prefix i) := Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  have honest : ¬ (owners A B).IsCorrupt trP.erase := fun h => h.elim hnoA hnoB
  obtain ⟨_,key⟩ := key
  rcases key with auth | ⟨_,hc⟩
  · obtain ⟨rj,loggedK,memK⟩ := hj
    have pub : k.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv loggedK _ memK
    have known := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le trP j) pub
    have hk := lift3 (Trace.prefix_le trP i) auth
    exact honest (hk.2.1 ▸ corrupt_of_canFlow known.2)
  · exact honest ((owners A B).isCorrupt_mono _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP i)) hc)

end Nssk_amended
