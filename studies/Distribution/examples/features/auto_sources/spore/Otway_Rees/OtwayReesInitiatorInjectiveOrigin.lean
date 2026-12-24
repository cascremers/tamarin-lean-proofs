import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesInitiatorAgreementOrigin
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace OtwayChecked

#tamarin_origin_kit same_StateA_2

namespace InitiatorUniqueness

#tamarin_disjointness

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {A B t : Bytes} {i : Nat} (h : ActionAt (build es) i (.user (Action.Commit_A A B t))) :
    ∃ (m k na lk : Bytes) (u : Nat) (ri : RuleInstance Action), t = ⟪m,k⟫ ∧
      es[i]? = some (.ev ri) ∧ ri.linear[1]? = some u ∧ es[u]? = some (.st (.user (Fact.StateA A B m na lk))) := by
  obtain ⟨ri,logged,mem⟩ := (actionAt_build trace_disjoint es i _).1 h
  obtain ⟨pre,r,σ,hs,step,pos,rfl,hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init,Reveal_Longterm_Key,A_1,B_1,S,B_2,A_2] at hm; done)
  have fields : A = σ.A ∧ B = σ.B ∧ t = ⟪σ.m,σ.kab⟫ := by simpa [A_2] using hm
  obtain ⟨rfl,rfl,rfl⟩ := fields
  have count : hs.length = 3 := by simpa [A_2] using step.checks.1
  match hs, count with
  | [v,w,u], _ =>
    have st := step.prem _ (List.getElem_mem (n := 2) (by simp [A_2]))
    exact ⟨_,_,_,_,u,_,rfl,logged,rfl,st.2⟩

private theorem unique {es : List (Entry Fact Action)} (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D t : Bytes} {i j : Nat} (hi : ActionAt (build es) i (.user (Action.Commit_A A B t)))
    (hj : ActionAt (build es) j (.user (Action.Commit_A C D t))) : i = j := by
  obtain ⟨m,k,n,lk,u,ri,ti,ei,li,si⟩ := commit_slot hr hi
  obtain ⟨m',k',n',lk',v,rj,tj,ej,lj,sj⟩ := commit_slot hr hj
  have eq := Tamarin.tuple_inj sig_known rfl (xs := [m,k]) (ys := [m',k']) (by simp) (ti.symm.trans tj)
  obtain rfl := (List.cons.inj eq).1
  obtain rfl := same_StateA_2 hr hl si sj
  exact (hl _ _ 1 1 _ _ _ ei ej li lj).1

theorem authenticated : injectiveagreement_A := by
  intro tr hr lin res A B t i hi
  rcases matched_A tr hr lin res A B t i hi with ⟨j,run,lt⟩ | rev
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨es,rfl,hes⟩ := build_of_reachable trace_disjoint hr
    have hl := (linear_build trace_disjoint es).1 lin
    exact ne (unique hes hl hk hi)
  · exact .inr rev

end InitiatorUniqueness
end OtwayChecked
