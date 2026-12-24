import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Theory
import Distribution.examples.features.auto_sources.spore.SpliceAS_3.SpliceAS3NonceInvariant

open DY Tamarin
open Tamarin.Notation

namespace SpliceAS_3.NonceSecurity

theorem confidential (peer : agreement_B) : (Secrecy) := by
  intro tr hr lin res ⟨A,B,n,i,hi,⟨j,hj⟩,noB,noA,noAS⟩
  obtain ⟨trP,rfl,hinv⟩ := reachable_invariant' rules rules_ok tr hr
  obtain ⟨ri,logged,mem⟩ := hi
  have secret := Trace.eventInv_of_eventLoggedAt ri i trP hinv logged _ mem
  change session A B n (trP.prefix i) ∨ .user (Action.Commit_B A B (payload n)) ∈ ri.actions at secret
  have full : session A B n trP := by
    rcases secret with key | commit
    · exact lift3 (Trace.prefix_le trP i) key
    · rcases peer _ hr lin res A B (payload n) i ⟨ri,logged,commit⟩ with ⟨l,⟨rl,ll,ml⟩,_⟩ | rev | rev | rev
      · have run := Trace.eventInv_of_eventLoggedAt rl l trP hinv ll _ ml
        obtain ⟨m,eq,key⟩ : ∃ m, payload n = payload m ∧ session A B m (trP.prefix l) := run
        have h := tuple_inj sig_known rfl (xs := [pub "C",pub "S",n]) (ys := [pub "C",pub "S",m]) (by simp) eq
        obtain rfl : n = m := by simpa using h
        exact lift3 (Trace.prefix_le trP l) key
      · exact (noA rev).elim
      · exact (noB rev).elim
      · exact (noAS rev).elim
  obtain ⟨rj,loggedK,memK⟩ := hj
  have p : n.Publishable (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv loggedK _ memK
  have known := Bytes.Publishable.mono_fast _ _ _ (Trace.prefix_le trP j) p
  have compromised : (owners A B).IsCorrupt trP.erase := full.2.1 ▸ corrupt_of_canFlow known.2
  exact compromised.elim (fun h => h.elim noA noB) noAS

end SpliceAS_3.NonceSecurity
