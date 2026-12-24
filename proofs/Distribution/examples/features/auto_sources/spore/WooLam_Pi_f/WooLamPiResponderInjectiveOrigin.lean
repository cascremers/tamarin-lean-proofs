import Distribution.examples.features.auto_sources.spore.WooLam_Pi_f.WooLamPiResponderAgreementOrigin
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace WooLamChecked
#tamarin_origin_kit same_StateB2_3

namespace ResponderUniqueness

#tamarin_disjointness

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es) {i : Nat} {A B t : Bytes}
    (seen : ActionAt (build es) i (.user (Action.Commit_B A B t))) :
    ∃ (nb lk msg : Bytes) (u : Nat) (ri : RuleInstance Action), t = payload nb ∧ es[i]? = some (.ev ri) ∧
      ri.linear[1]? = some u ∧ es[u]? = some (.st (.user (Fact.StateB2 A B lk nb msg))) := by
  obtain ⟨ri,logged,mem⟩ := (actionAt_build trace_disjoint es i _).1 seen
  obtain ⟨pre,r,σ,hs,step,pos,rfl,hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init,Reveal_Longterm_Key,A_to_B_1,B_to_A,A_to_B_2,B_to_S,S_to_B,B_from_S] at hm; done)
  have fields : A = σ.a ∧ B = σ.B ∧ t = payload σ.nb := by simpa [B_from_S,payload] using hm
  obtain ⟨rfl,rfl,rfl⟩ := fields
  have count : hs.length = 3 := by simpa [B_from_S] using step.checks.1
  match hs, count with
  | [v,u,w], _ =>
    have st := step.prem _ (List.getElem_mem (n := 1) (by simp [B_from_S]))
    exact ⟨_,_,_,u,_,rfl,logged,rfl,st.2⟩

private theorem unique {es : List (Entry Fact Action)} (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D t : Bytes} {i j : Nat} (hi : ActionAt (build es) i (.user (Action.Commit_B A B t)))
    (hj : ActionAt (build es) j (.user (Action.Commit_B C D t))) : i = j := by
  obtain ⟨n,lk,msg,u,ri,ti,ei,li,si⟩ := commit_slot hr hi
  obtain ⟨m,lk',msg',v,rj,tj,ej,lj,sj⟩ := commit_slot hr hj
  have eq := Tamarin.tuple_inj sig_known rfl (xs := [pub "A",pub "B",n]) (ys := [pub "A",pub "B",m]) (by simp) (ti.symm.trans tj)
  have en : n = m := by simpa using eq
  subst m
  obtain rfl := same_StateB2_3 hr hl si sj
  exact (hl _ _ 1 1 _ _ _ ei ej li lj).1

theorem authenticated : injectiveagreement_B := by
  intro tr hr lin res A B t i hi
  rcases matched_B tr hr lin res A B t i hi with ⟨j,run,lt⟩ | rev
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨es,rfl,hes⟩ := build_of_reachable trace_disjoint hr
    exact ne (unique hes ((linear_build trace_disjoint es).1 lin) hk hi)
  · exact .inr rev

end ResponderUniqueness
end WooLamChecked
