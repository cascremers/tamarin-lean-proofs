import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiInvariant

open DY Tamarin

namespace WooLamChecked

theorem confidential : Secrecy := by
  intro tr hr _ _ ⟨A,B,k,i,hi,⟨j,hj⟩,hnoB,hnoA⟩
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have key : keyAt k (owner A) (trP.prefix i) ∨ keyAt k (owner B) (trP.prefix i) :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  obtain ⟨rj,loggedK,memK⟩ := hj
  have p : k.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv loggedK _ memK
  have known := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le trP j) p
  have breach {X : Bytes} (h : keyAt k (owner X) (trP.prefix i)) : (owner X).IsCorrupt trP.erase := by
    have le := Bytes.label.mono k _ _ (Trace.prefix_le trP i) (Bytes.wellFormed_of_invariant _ _ h.1)
    exact h.2 ▸ le.symm ▸ corrupt_of_canFlow known.2
  exact key.elim (fun h => hnoA (breach h)) (fun h => hnoB (breach h))

end WooLamChecked
