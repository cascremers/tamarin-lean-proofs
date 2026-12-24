import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesResponderAgreementOrigin
import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesInitiatorInjectiveOrigin
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace OtwayChecked

#tamarin_origin_kit same_StateB_3

namespace ResponderUniqueness

open InitiatorUniqueness (trace_disjoint)

#tamarin_proof_kit

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {A B t : Bytes} {i : Nat} (h : ActionAt (build es) i (.user (Action.Commit_B A B t))) :
    ∃ (m k nb lk c : Bytes) (u v w : Nat) (ri : RuleInstance Action), t = ⟪m,k⟫ ∧
      es[i]? = some (.ev ri) ∧ ri.linear[1]? = some u ∧ es[u]? = some (.st (.user (Fact.StateB A B m nb lk))) ∧
      es[v]? = some (.st (.user (Fact.LongtermKey lk B))) ∧ es[w]? = some (.st (.In ⟪m,c,senc(⟪pub "4",nb,k⟫,lk)⟫)) := by
  obtain ⟨ri,logged,mem⟩ := (actionAt_build trace_disjoint es i _).1 h
  obtain ⟨pre,r,σ,hs,step,pos,rfl,hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init,Reveal_Longterm_Key,A_1,B_1,S,B_2,A_2] at hm; done)
  have fields : A = σ.a ∧ B = σ.B ∧ t = ⟪σ.m,σ.kab⟫ := by simpa [B_2] using hm
  obtain ⟨rfl,rfl,rfl⟩ := fields
  have count : hs.length = 3 := by simpa [B_2] using step.checks.1
  match hs, count with
  | [v,w,u], _ =>
    have st := step.prem _ (List.getElem_mem (n := 2) (by simp [B_2]))
    have sk := step.prem _ (List.getElem_mem (n := 0) (by simp [B_2]))
    have pin := step.prem _ (List.getElem_mem (n := 1) (by simp [B_2]))
    exact ⟨_,_,_,_,_,u,v,w,_,rfl,logged,rfl,st.2,sk.2,pin.2⟩

private theorem current_fact {es : List (Entry Fact Action)} {trP : ProofTrace} (he : trP.erase = build es)
    (hinv : trP.Invariant) {i : Nat} {f : LFact Fact} (slot : es[i]? = some (.st f)) :
    PersistentGlobalState.GlobalStateInv.Invariant f trP := by
  have stored : (trP.erase.at? i : Option (StE Fact)) = some ⟨f⟩ := by
    rw [he,at?_build_st trace_disjoint,slot]; rfl
  exact PersistentGlobalState.GlobalStateInv.invariant_mono f _ _ (Trace.prefix_le trP i) (stored_inv hinv stored)

private theorem checked_key {es : List (Entry Fact Action)} {trP : ProofTrace} (he : trP.erase = build es) (hinv : trP.Invariant)
    {m k nb lk c A B : Bytes} {u v w : Nat} (st : es[u]? = some (.st (.user (Fact.StateB A B m nb lk))))
    (sk : es[v]? = some (.st (.user (Fact.LongtermKey lk B)))) (pin : es[w]? = some (.st (.In ⟪m,c,senc(⟪pub "4",nb,k⟫,lk)⟫))) :
    accepted false A B m nb k trP := by
  have hi : ⟪m,c,senc(⟪pub "4",nb,k⟫,lk)⟫.Publishable trP := current_fact he hinv pin
  exact read_reply (s := false) (current_fact he hinv sk) (current_fact he hinv st)
    (tuple_args_publishable sig_known rfl hi (by simp) (senc(⟪pub "4",nb,k⟫,lk)) (by simp))

private theorem unique {es : List (Entry Fact Action)} {trP : ProofTrace} (he : trP.erase = build es)
    (hinv : trP.Invariant) (hr : ReachableE rules es) (hl : LinearE es) {A B C D t : Bytes} {i j : Nat}
    (hi : ActionAt (build es) i (.user (Action.Commit_B A B t))) (hj : ActionAt (build es) j (.user (Action.Commit_B C D t)))
    (honest : ¬ (owners A B).IsCorrupt trP.erase) : i = j := by
  obtain ⟨m,k,n,lk,c,u,v,w,ri,ti,ei,li,st,sk,pin⟩ := commit_slot hr hi
  obtain ⟨m',k',n',lk',c',u',v',w',rj,tj,ej,lj,st',sk',pin'⟩ := commit_slot hr hj
  have eq := Tamarin.tuple_inj sig_known rfl (xs := [m,k]) (ys := [m',k']) (by simp) (ti.symm.trans tj)
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨rfl,rfl⟩ := eq
  rcases checked_key he hinv st sk pin with ⟨_,key,_⟩ | ⟨_,rev⟩
  · have secret : ¬ (k.label trP).CanFlow Label.pub trP.erase := fun flow => honest (key.2.1 ▸ corrupt_of_canFlow flow)
    rcases checked_key he hinv st' sk' pin' with ⟨_,key',_⟩ | ⟨p,_⟩
    · have huse := (key.2.2.resolve_right secret).symm.trans (key'.2.2.resolve_right secret)
      have terms : node "session" [A,B,m,n] = node "session" [C,D,m,n'] := by simpa [keyUse] using huse
      have hn : n = n' := by simpa using (List.cons.inj (List.cons.inj (List.cons.inj (node_inj terms).2).2).2).2
      subst n'
      obtain rfl := same_StateB_3 hr hl st st'
      exact (hl _ _ 1 1 _ _ _ ei ej li lj).1
    · exact False.elim (secret p.2)
  · exact False.elim (honest (.inr rev))

theorem authenticated : injectiveagreement_B := by
  intro tr hr lin res A B t i hi
  by_cases ha : ∃ j, ActionAt tr j (.user (Action.Reveal A))
  · exact .inr (.inl ha)
  by_cases hb : ∃ j, ActionAt tr j (.user (Action.Reveal B))
  · exact .inr (.inr hb)
  rcases matched_B tr hr lin res A B t i hi with ⟨j,run,lt⟩ | rev
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨trP,he,hinv⟩ := reachable_invariantU rules rules_ok tr hr
    obtain ⟨es,rfl,hes⟩ := build_of_reachable trace_disjoint hr
    have hl := (linear_build trace_disjoint es).1 lin
    have honest : ¬ (owners A B).IsCorrupt trP.erase := by rw [he]; exact fun r => r.elim ha hb
    exact ne (unique he hinv hes hl hi hk honest).symm
  · exact .inr rev

end ResponderUniqueness
end OtwayChecked
