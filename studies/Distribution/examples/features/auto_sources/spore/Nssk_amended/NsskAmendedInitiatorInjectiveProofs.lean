import Distribution.examples.features.auto_sources.spore.Nssk_amended.Theory
import Distribution.examples.features.auto_sources.spore.Nssk_amended.NsskAmendedResponderInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Nssk_amended.NsskAmendedInitiatorAgreementProofs
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Nssk_amended

#tamarin_origin_kit same_StateA3_3

namespace InitiatorUniqueness
open Authentication

open ResponderUniqueness (trace_disjoint)

#tamarin_proof_kit

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {A B t : Bytes} {i : Nat} (h : ActionAt (build es) i (.user (Action.Commit_A A B t))) :
    ∃ (nb k lk na mb mb2 : Bytes) (u : Nat) (ri : RuleInstance Action), t = payload nb k ∧
      es[i]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.StateA3 A B lk na mb k mb2))) := by
  obtain ⟨ri,logged,mem⟩ := (actionAt_build trace_disjoint es i _).1 h
  obtain ⟨pre,r,σ,hs,step,pos,rfl,hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init,Reveal_Longterm_Key,A_to_B1,B_to_A1,A_to_S,S_to_A,A_to_B2,B_to_A2,A_to_B3,B_from_A] at hm; done)
  have fields : A = σ.A ∧ B = σ.B ∧ t = payload σ.nb σ.kab := by simpa [A_to_B3,payload] using hm
  obtain ⟨rfl,rfl,rfl⟩ := fields
  have count : hs.length = 3 := by simpa [A_to_B3] using step.checks.1
  match hs, count with
  | [u,v,w], _ =>
    have st := step.prem _ (List.getElem_mem (n := 0) (by simp [A_to_B3]))
    exact ⟨_,_,_,_,_,_,u,_,rfl,logged,rfl,st.2⟩

private theorem current_key {es : List (Entry Fact Action)} {trP : ProofTrace} (he : trP.erase = build es)
    (hinv : trP.Invariant) {u : Nat} {A B lk na mb k mb2 : Bytes}
    (st : es[u]? = some (.st (.user (Fact.StateA3 A B lk na mb k mb2)))) : acceptedFor A B na k trP := by
  have stored : (trP.erase.at? u : Option (StE Fact)) = some ⟨.user (Fact.StateA3 A B lk na mb k mb2)⟩ := by
    rw [he,at?_build_st trace_disjoint,st]; rfl
  exact PersistentGlobalState.GlobalStateInv.invariant_mono _ _ _ (Trace.prefix_le trP u) (stored_inv hinv stored)

theorem unique {es : List (Entry Fact Action)} {trP : ProofTrace} (he : trP.erase = build es)
    (hinv : trP.Invariant) (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D t : Bytes} {i j : Nat} (hi : ActionAt (build es) i (.user (Action.Commit_A A B t)))
    (hj : ActionAt (build es) j (.user (Action.Commit_A C D t))) (honest : ¬ (owners A B).IsCorrupt trP.erase) : i = j := by
  obtain ⟨n,k,lk,na,mb,mb2,u,ri,ti,ei,li,si⟩ := commit_slot hr hi
  obtain ⟨m,k',lk',na',mb',mb2',v,rj,tj,ej,lj,sj⟩ := commit_slot hr hj
  have eq := tuple_inj sig_known rfl (xs := [pub "A",pub "B",n,k]) (ys := [pub "A",pub "B",m,k']) rfl (ti.symm.trans tj)
  have ek : k = k' := by simpa using (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).2
  subst k'
  rcases current_key he hinv si with auth | ⟨_,rev⟩
  · have secret : ¬ (k.label trP).CanFlow Label.pub trP.erase := fun h => honest (auth.2.1 ▸ corrupt_of_canFlow h)
    rcases current_key he hinv sj with auth' | ⟨p,_⟩
    · have huse := (auth.2.2.resolve_right secret).symm.trans (auth'.2.2.resolve_right secret)
      have terms : node "session" [A,B,na] = node "session" [C,D,na'] := by simpa [sessionUse] using huse
      have hn : na = na' := by simpa using (List.cons.inj (List.cons.inj (node_inj terms).2).2).2
      subst na'
      obtain rfl := same_StateA3_3 hr hl si sj
      exact (hl _ _ 0 0 _ _ _ ei ej li lj).1
    · exact False.elim (secret p.2)
  · exact False.elim (honest rev)

end InitiatorUniqueness

theorem injectiveagreement_A_proof : injectiveagreement_A := by
  intro tr hr lin res A B t i hi
  by_cases ha : ∃ j, ActionAt tr j (.user (Action.Reveal A))
  · exact .inr (.inl ha)
  by_cases hb : ∃ j, ActionAt tr j (.user (Action.Reveal B))
  · exact .inr (.inr hb)
  rcases agreement_A_proof tr hr lin res A B t i hi with ⟨j,run,lt⟩ | rev
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨trP,he,hinv⟩ := reachable_invariant' rules Authentication.rules_ok tr hr
    obtain ⟨es,rfl,hes⟩ := build_of_reachable ResponderUniqueness.trace_disjoint hr
    have hl := (linear_build ResponderUniqueness.trace_disjoint es).1 lin
    have honest : ¬ (Authentication.owners A B).IsCorrupt trP.erase := by rw [he]; exact fun r => r.elim ha hb
    exact ne (InitiatorUniqueness.unique he hinv hes hl hi hk honest).symm
  · exact .inr rev

end Nssk_amended
