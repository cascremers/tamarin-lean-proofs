import Distribution.examples.features.auto_sources.spore.SpliceAS_3.Theory
import Distribution.examples.features.auto_sources.spore.SpliceAS_3.SpliceAS3InitiatorAgreementProofs
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace SpliceAS_3
#tamarin_origin_kit same_StateC2_5

namespace InitiatorUniqueness

#tamarin_disjointness

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es) {i : Nat} {A B t : Bytes}
    (seen : ActionAt (build es) i (.user (Action.Commit_A A B t))) :
    ∃ (nb asName lk n1 t0 l pkS : Bytes) (u : Nat) (ri : RuleInstance Action), t = NonceSecurity.payload nb ∧ es[i]? = some (.ev ri) ∧
      ri.linear[1]? = some u ∧ es[u]? = some (.st (.user (Fact.StateC2 A asName B lk n1 nb t0 l pkS))) := by
  obtain ⟨ri,logged,mem⟩ := (actionAt_build trace_disjoint es i _).1 seen
  obtain ⟨pre,r,σ,hs,step,pos,rfl,hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Register_pk,Get_pk,Reveal_ltk,C_to_AS,AS_send_key,C_to_S,S_to_AS,S_to_C,C_from_S] at hm; done)
  have fields : A = σ.C ∧ B = σ.S ∧ t = NonceSecurity.payload σ.n2 := by simpa [C_from_S,NonceSecurity.payload] using hm
  obtain ⟨rfl,rfl,rfl⟩ := fields
  have count : hs.length = 3 := by simpa [C_from_S] using step.checks.1
  match hs, count with
  | [v,u,w], _ =>
    have st := step.prem _ (List.getElem_mem (n := 1) (by simp [C_from_S]))
    exact ⟨_,_,_,_,_,_,_,u,_,rfl,logged,rfl,st.2⟩

private theorem unique {es : List (Entry Fact Action)} (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D t : Bytes} {i j : Nat} (hi : ActionAt (build es) i (.user (Action.Commit_A A B t)))
    (hj : ActionAt (build es) j (.user (Action.Commit_A C D t))) : i = j := by
  obtain ⟨n,_,_,_,_,_,_,u,ri,ti,ei,li,si⟩ := commit_slot hr hi
  obtain ⟨m,_,_,_,_,_,_,v,rj,tj,ej,lj,sj⟩ := commit_slot hr hj
  have eq := Tamarin.tuple_inj NonceSecurity.sig_known rfl (xs := [pub "C",pub "S",n]) (ys := [pub "C",pub "S",m]) (by simp) (ti.symm.trans tj)
  have en : n = m := by simpa using eq
  subst m
  obtain rfl := same_StateC2_5 hr hl si sj
  exact (hl _ _ 1 1 _ _ _ ei ej li lj).1

end InitiatorUniqueness

open InitiatorUniqueness

theorem injectiveagreement_A_proof : injectiveagreement_A := by
  intro tr hr lin res A B t i hi
  rcases agreement_A_proof tr hr lin res A B t i hi with ⟨j,run,lt⟩ | rev
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨es,rfl,hes⟩ := build_of_reachable trace_disjoint hr
    exact ne (unique hes ((linear_build trace_disjoint es).1 lin) hk hi)
  · exact .inr rev

end SpliceAS_3
