import Distribution.examples.features.auto_sources.spore.Nssk_amended.Theory
import Distribution.examples.features.auto_sources.spore.Nssk_amended.NsskAmendedResponderAgreementProofs
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Nssk_amended

#tamarin_origin_kit same_StateB2_3

namespace ResponderUniqueness
open Authentication

#tamarin_disjointness

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {A B t : Bytes} {i : Nat} (h : ActionAt (build es) i (.user (Action.Commit_B A B t))) :
    ∃ (nb k lk : Bytes) (u : Nat) (ri : RuleInstance Action), t = payload (app sig "dec" [nb]) k ∧
      es[i]? = some (.ev ri) ∧ ri.linear[0]? = some u ∧ es[u]? = some (.st (.user (Fact.StateB2 A B lk nb k))) := by
  obtain ⟨ri,logged,mem⟩ := (actionAt_build trace_disjoint es i _).1 h
  obtain ⟨pre,r,σ,hs,step,pos,rfl,hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init,Reveal_Longterm_Key,A_to_B1,B_to_A1,A_to_S,S_to_A,A_to_B2,B_to_A2,A_to_B3,B_from_A] at hm; done)
  have fields : A = σ.x ∧ B = σ.B ∧ t = payload (app sig "dec" [σ.nb]) σ.kab := by simpa [B_from_A,payload] using hm
  obtain ⟨rfl,rfl,rfl⟩ := fields
  have count : hs.length = 3 := by simpa [B_from_A] using step.checks.1
  match hs, count with
  | [u,v,w], _ =>
    have st := step.prem _ (List.getElem_mem (n := 0) (by simp [B_from_A]))
    exact ⟨_,_,_,u,_,rfl,logged,rfl,st.2⟩

theorem unique {es : List (Entry Fact Action)} (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D t : Bytes} {i j : Nat} (hi : ActionAt (build es) i (.user (Action.Commit_B A B t)))
    (hj : ActionAt (build es) j (.user (Action.Commit_B C D t))) : i = j := by
  obtain ⟨n,k,lk,u,ri,ti,ei,li,si⟩ := commit_slot hr hi
  obtain ⟨m,k',lk',v,rj,tj,ej,lj,sj⟩ := commit_slot hr hj
  have eq : ⟪pub "A",pub "B",app sig "dec" [n],k⟫ = ⟪pub "A",pub "B",app sig "dec" [m],k'⟫ := ti.symm.trans tj
  have fields := Tamarin.tuple_inj sig_known rfl (xs := [pub "A",pub "B",app sig "dec" [n],k])
    (ys := [pub "A",pub "B",app sig "dec" [m],k']) (by simp) eq
  have he : app sig "dec" [n] = app sig "dec" [m] := (List.cons.inj (List.cons.inj (List.cons.inj fields).2).2).1
  rw [app_free sig_known rfl (by decide),app_free sig_known rfl (by decide)] at he
  have hn : n = m := by simpa using (node_inj he).2
  subst m
  obtain rfl := same_StateB2_3 hr hl si sj
  exact (hl _ _ 0 0 _ _ _ ei ej li lj).1

end ResponderUniqueness

theorem injectiveagreement_B_proof : injectiveagreement_B := by
  intro tr hr lin res A B t i hi
  rcases agreement_B_proof tr hr lin res A B t i hi with ⟨j,run,lt⟩ | rev
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨es,rfl,hes⟩ := build_of_reachable ResponderUniqueness.trace_disjoint hr
    have hl := (linear_build ResponderUniqueness.trace_disjoint es).1 lin
    exact ne (ResponderUniqueness.unique hes hl hk hi)
  · exact .inr rev

end Nssk_amended
