import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Theory
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.WideMouthedFrogLoweInitiatorInjectiveProofs
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.WideMouthedFrogLoweResponderAgreementProofs

open DY Tamarin
open Tamarin.Notation

namespace WmFrogLowe.ResponderUniqueness
open Authentication
open InitiatorUniqueness (trace_disjoint)

#tamarin_proof_kit

private theorem nonce_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {u : Nat} {A B lk k nb : Bytes} (stored : es[u]? = some (.st (.user (Fact.StateB A B lk k nb)))) :
    ∃ n, nb = freshValue n ∧ u = n + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, step, eq, rfl⟩ := fact_origin hr stored
  have hm := List.getElem_mem hc
  rw [eq] at hm
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, A_to_S, S_to_B, B_to_A, A_to_B, B_from_A] at hm; done)
  have hc0 : c = 0 := by
    have hh : c < 1 := by simpa [B_to_A] using hc
    omega
  subst hc0
  have fields : Fact.StateB σ.a σ.B σ.kbs σ.kab (freshValue pre.length) = Fact.StateB A B lk k nb := by
    simpa [B_to_A, B_to_A.nb, freshVec_get] using eq
  have vals := Fact.StateB.inj fields
  exact ⟨pre.length, vals.2.2.2.2.symm, by change pre.length + 1 + 1 + 0 = _; omega⟩

private theorem commit_inputs {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {i : Nat} {A B t : Bytes} (seen : ActionAt (build es) i (.user (Action.Commit_B A B t))) :
    ∃ (k nb lk : Bytes) (n v : Nat) (ri : RuleInstance Action), t = payload k ∧ nb = freshValue n ∧
      es[i]? = some (.ev ri) ∧ ri.linear[0]? = some (n+2) ∧
      es[n+2]? = some (.st (.user (Fact.StateB A B lk k nb))) ∧
      es[v]? = some (.st (.In senc(⟪pub "4",app sig "succ" [nb]⟫,k))) := by
  obtain ⟨ri, logged, mem⟩ := (actionAt_build trace_disjoint es i _).1 seen
  obtain ⟨pre,r,σ,hs,step,pos,rfl,hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, A_to_S, S_to_B, B_to_A, A_to_B, B_from_A] at hm; done)
  have fields : A = σ.a ∧ B = σ.B ∧ t = payload σ.kab := by simpa [B_from_A,payload] using hm
  obtain ⟨rfl,rfl,rfl⟩ := fields
  have len : hs.length = 3 := by simpa [B_from_A] using step.checks.1
  match hs, len with
  | [u,v,w], _ =>
    have st := step.prem _ (List.getElem_mem (n := 0) (by simp [B_from_A]))
    have pin := step.prem _ (List.getElem_mem (n := 1) (by simp [B_from_A]))
    change _ ∧ es[u]? = some (.st (.user (Fact.StateB σ.a σ.B σ.kbs σ.kab σ.nb))) at st
    obtain ⟨n,hn,rfl⟩ := nonce_slot hr st.2
    exact ⟨_,_,_,n,v,_,rfl,hn,logged,rfl,st.2,pin.2⟩

private theorem current_fact {es : List (Entry Fact Action)} {trP : ProofTrace} (he : trP.erase = build es)
    (hinv : trP.Invariant) {i : Nat} {f : LFact Fact} (slot : es[i]? = some (.st f)) :
    PersistentGlobalState.GlobalStateInv.Invariant f trP := by
  have stored : (trP.erase.at? i : Option (StE Fact)) = some ⟨f⟩ := by
    rw [he,at?_build_st trace_disjoint,slot]; rfl
  exact PersistentGlobalState.GlobalStateInv.invariant_mono f _ _ (Trace.prefix_le trP i) (stored_inv hinv stored)

private theorem same_challenge {es : List (Entry Fact Action)} (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D k n m : Bytes} (left : acknowledged A B k n (build es)) (right : acknowledged C D k m (build es)) :
    n = m := by
  obtain ⟨i,u,ri,ei,ai,li,si⟩ := left
  obtain ⟨j,v,rj,ej,aj,lj,sj⟩ := right
  have ij := InitiatorUniqueness.unique hr hl (A := A) (B := B) (C := C) (D := D) (t := payload k)
    (i := i) (j := j) ⟨ri,ei,ai⟩ ⟨rj,ej,aj⟩
  subst j
  obtain rfl := eventLoggedAt_unique ei ej
  obtain rfl := Option.some.inj (li.symm.trans lj)
  have eq : senc(⟪pub "3",n⟫,k) = senc(⟪pub "3",m⟫,k) := by simpa using si.symm.trans sj
  rw [app_free sig_known rfl (by decide),app_free sig_known rfl (by decide)] at eq
  have msg := (List.cons.inj (node_inj eq).2).1
  simpa using (tuple_inj sig_known rfl (xs := [pub "3",n]) (ys := [pub "3",m]) rfl msg)

theorem unique_when_honest {es : List (Entry Fact Action)} {trP : ProofTrace} (he : trP.erase = build es)
    (hinv : trP.Invariant) (hr : ReachableE rules es) (hl : LinearE es) {A B C D t : Bytes} {i j : Nat}
    (hi : ActionAt (build es) i (.user (Action.Commit_B A B t))) (hj : ActionAt (build es) j (.user (Action.Commit_B C D t)))
    (honest : ¬ (owners A B).IsCorrupt trP.erase) : i = j := by
  obtain ⟨k,nb,lk,n,v,ri,tk,hn,ei,li,st,inp⟩ := commit_inputs hr hi
  obtain ⟨k',nb',lk',n',v',rj,tk',hn',ej,lj,st',inp'⟩ := commit_inputs hr hj
  have eq := tuple_inj sig_known rfl (xs := [pub "A",pub "B",k]) (ys := [pub "A",pub "B",k']) rfl (tk.symm.trans tk')
  have keq : k = k' := by simpa using eq
  subst k'
  have sk : accepted A B k trP := (current_fact he hinv st).1
  have sk' : accepted C D k trP := (current_fact he hinv st').1
  have secret : ¬ k.Publishable trP := by
    intro known
    rcases sk with key | ⟨_,rev⟩
    · exact honest (key.2.1 ▸ corrupt_of_canFlow known.2)
    · exact honest rev
  have ack := (acknowledged_or_public sk (current_fact he hinv inp)).resolve_right secret
  have ack' := (acknowledged_or_public sk' (current_fact he hinv inp')).resolve_right secret
  rw [he] at ack ack'
  have ne := same_challenge hr hl ack ack'
  obtain rfl := (freshValue_inj₂ (hn.symm.trans (ne.trans hn'))).1
  exact (hl _ _ 0 0 _ _ _ ei ej li lj).1

end WmFrogLowe.ResponderUniqueness

namespace WmFrogLowe
open Authentication

theorem injectiveagreement_B_proof : injectiveagreement_B := by
  intro tr hr lin res A B t i hi
  by_cases ha : ∃ j, ActionAt tr j (.user (Action.Reveal A))
  · exact .inr (.inl ha)
  by_cases hb : ∃ j, ActionAt tr j (.user (Action.Reveal B))
  · exact .inr (.inr hb)
  rcases agreement_B_proof tr hr lin res A B t i hi with ⟨j,run,lt⟩ | compromised
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨trP,he,hinv⟩ := reachable_invariantP rules rules_ok tr hr
    obtain ⟨es,rfl,hes⟩ := build_of_reachable InitiatorUniqueness.trace_disjoint hr
    have honest : ¬ (owners A B).IsCorrupt trP.erase := by rw [he]; exact fun r => r.elim ha hb
    exact ne (ResponderUniqueness.unique_when_honest he hinv hes ((linear_build InitiatorUniqueness.trace_disjoint es).1 lin) hi hk honest).symm
  · exact .inr compromised

end WmFrogLowe
