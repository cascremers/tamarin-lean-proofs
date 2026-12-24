import Distribution.examples.features.auto_sources.spore.Yahalom.Theory
import Distribution.examples.features.auto_sources.spore.Yahalom.YahalomInitiatorAgreementProofs
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Yahalom.ResponderNonce

set_option hygiene false in
local macro "select_origin " h:term : tactic =>
  `(tactic| (
  rcases mem_rules $h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, Reveal_Shortterm_Key, A_1, B_1, S_1, A_2, B_2] at hm; done)))

#tamarin_disjointness

private theorem nonce_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {u : Nat} {A B na nb : Bytes} (stored : es[u]? = some (.st (.user (Fact.StateB1 B A na nb)))) :
    ∃ n, nb = freshValue n ∧ u = n + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, step, eq, rfl⟩ := fact_origin hr stored
  have hm := List.getElem_mem hc
  rw [eq] at hm
  select_origin step.mem
  have hc0 : c = 0 := by
    have hh : c < 1 := by simpa [B_1] using hc
    omega
  subst hc0
  have fields : Fact.StateB1 σ.yB σ.yA σ.yna (freshValue pre.length) = Fact.StateB1 B A na nb := by
    simpa [B_1, B_1.nb, freshVec_get] using eq
  have vals := Fact.StateB1.inj fields
  exact ⟨pre.length, vals.2.2.2.symm, by change pre.length + 1 + 1 + 0 = _; omega⟩

private theorem running_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es) {i : Nat} {A B na nb : Bytes}
    (seen : ActionAt (build es) i (.user (Action.RunningB B A ⟪na,nb⟫))) :
    ∃ n, nb = freshValue n ∧ es[n+2]? = some (.st (.user (Fact.StateB1 B A na nb))) := by
  obtain ⟨ri, logged, mem⟩ := (actionAt_build trace_disjoint es i _).1 seen
  obtain ⟨pre, r, σ, hs, step, pos, rfl, hm⟩ := user_action_origin hr logged mem
  select_origin step.mem
  have vals : B = σ.yB ∧ A = σ.yA ∧ ⟪na,nb⟫ = ⟪σ.yna, B_1.nb (freshVec pre.length B_1.nFresh)⟫ := by
    simpa [B_1] using hm
  obtain ⟨rfl,rfl,eq⟩ := vals
  have hh := tuple_inj InitiatorAgreement.sig_known rfl (by simp) eq
  simp only [List.cons.injEq, and_true] at hh
  obtain ⟨rfl, rfl⟩ := hh
  refine ⟨pre.length, by change freshValue (pre.length+0) = _; rfl, ?_⟩
  exact step.conc 0 (by simp [B_1])

theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {i : Nat} {A B k na nb : Bytes} (seen : ActionAt (build es) i (.user (Action.CommitB B A ⟪k,na,nb⟫))) :
    ∃ (n : Nat) (ri : RuleInstance Action), nb = freshValue n ∧
      es[n+2]? = some (.st (.user (Fact.StateB1 B A na nb))) ∧ es[i]? = some (.ev ri) ∧ ri.linear[0]? = some (n+2) := by
  obtain ⟨ri, logged, mem⟩ := (actionAt_build trace_disjoint es i _).1 seen
  obtain ⟨pre, r, σ, hs, step, pos, rfl, hm⟩ := user_action_origin hr logged mem
  select_origin step.mem
  have vals : B = σ.yB ∧ A = σ.yA ∧ ⟪k,na,nb⟫ = ⟪σ.ykab,σ.yna,σ.nb⟫ := by simpa [B_2] using hm
  obtain ⟨rfl,rfl,eq⟩ := vals
  have hh := tuple_inj InitiatorAgreement.sig_known rfl (by simp) eq
  simp only [List.cons.injEq, and_true] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  have len : hs.length = 3 := by simpa [B_2] using step.checks.1
  match hs, len with
  | [u,v,w], _ =>
    have hp := step.prem _ (List.getElem_mem (n := 0) (by simp [B_2]))
    change _ ∧ es[u]? = some (.st (.user (Fact.StateB1 σ.yB σ.yA σ.yna σ.nb))) at hp
    obtain ⟨n, hn, rfl⟩ := nonce_slot hr hp.2
    exact ⟨n, _, hn, hp.2, logged, rfl⟩

private theorem initiator_commit {tr : ExecTrace} (hr : tr.Reachable transition) {A B k na nb : Bytes} {j : Nat}
    (seen : ActionAt tr j (.user (Action.RunningA A B ⟪k,na,nb⟫))) :
    ActionAt tr j (.user (Action.CommitA A B ⟪na,nb⟫)) := by
  obtain ⟨r,σ,b,mem,_,hm,siblings⟩ := action_siblings trace_disjoint hr seen
  select_origin mem
  have vals : A = σ.xA ∧ B = σ.xB ∧ ⟪k,na,nb⟫ = ⟪σ.xkab,σ.na,σ.xnb⟫ := by simpa [A_2] using hm
  obtain ⟨rfl,rfl,eq⟩ := vals
  have hh := tuple_inj InitiatorAgreement.sig_known rfl (by simp) eq
  simp only [List.cons.injEq, and_true] at hh
  obtain ⟨rfl,rfl,rfl⟩ := hh
  exact siblings _ (by simp [A_2])

/-- An earlier initiator run on this responder's fresh challenge used the
initiator nonce recorded in the responder's own linear state. -/
theorem finish {tr : ExecTrace} (hr : tr.Reachable transition) (lin : Linear Action tr)
    (res : Restrictions tr) {A B k na nb : Bytes} {i : Nat}
    (accept : ActionAt tr i (.user (Action.CommitB B A ⟪k,na,nb⟫)))
    (candidate : ∃ na' j, ActionAt tr j (.user (Action.RunningA A B ⟪k,na',nb⟫)) ∧ j < i) :
    (∃ j, ActionAt tr j (.user (Action.RunningA A B ⟪k,na,nb⟫)) ∧ j < i) ∨
    (∃ j, ActionAt tr j (.user (Action.Compromise A))) ∨ (∃ j, ActionAt tr j (.user (Action.Compromise B))) := by
  obtain ⟨na',j,started,lt⟩ := candidate
  have commit := initiator_commit hr started
  rcases noninjectiveagreement_A_proof tr hr lin res A B _ j commit with ⟨q,responded,_⟩ | compromised
  · obtain ⟨es,rfl,hes⟩ := build_of_reachable trace_disjoint hr
    obtain ⟨n,_,hn,state,_,_⟩ := commit_slot hes accept
    obtain ⟨m,hm,state'⟩ := running_slot hes responded
    obtain rfl := (freshValue_inj₂ (hn.symm.trans hm)).1
    rw [state] at state'
    have eq := Fact.StateB1.inj (LFact.user.inj (Entry.st.inj (Option.some.inj state')))
    exact .inl ⟨j, eq.2.2.1 ▸ started,lt⟩
  · exact .inr compromised

end Yahalom.ResponderNonce
