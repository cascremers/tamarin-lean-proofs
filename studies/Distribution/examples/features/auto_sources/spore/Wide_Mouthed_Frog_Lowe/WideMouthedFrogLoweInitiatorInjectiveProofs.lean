import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.Theory
import Distribution.examples.features.auto_sources.spore.Wide_Mouthed_Frog_Lowe.WideMouthedFrogLoweInitiatorAgreementProofs
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace WmFrogLowe.InitiatorUniqueness

#tamarin_disjointness

private theorem key_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {u : Nat} {A B lk ts key : Bytes} (stored : es[u]? = some (.st (.user (Fact.StateA A B lk ts key)))) :
    ∃ n, key = freshValue n ∧ u = n + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, step, eq, rfl⟩ := fact_origin hr stored
  have hm := List.getElem_mem hc
  rw [eq] at hm
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, A_to_S, S_to_B, B_to_A, A_to_B, B_from_A] at hm; done)
  have hc0 : c = 0 := by
    have hh : c < 1 := by simpa [A_to_S] using hc
    omega
  subst hc0
  have fields : Fact.StateA σ.A σ.B σ.kas (freshValue pre.length) (freshValue (pre.length+1)) = Fact.StateA A B lk ts key := by
    simpa [A_to_S, A_to_S.ta, A_to_S.kab, freshVec_get] using eq
  have vals := Fact.StateA.inj fields
  exact ⟨pre.length+1, vals.2.2.2.2.symm, by change pre.length + 2 + 1 + 0 = _; omega⟩

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {i : Nat} {A B t : Bytes} (seen : ActionAt (build es) i (.user (Action.Commit_A A B t))) :
    ∃ (k : Bytes) (n : Nat) (ri : RuleInstance Action), t = Authentication.payload k ∧ k = freshValue n ∧
      es[i]? = some (.ev ri) ∧ ri.linear[0]? = some (n+2) := by
  obtain ⟨ri, logged, mem⟩ := (actionAt_build trace_disjoint es i _).1 seen
  obtain ⟨pre, r, σ, hs, step, pos, rfl, hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, A_to_S, S_to_B, B_to_A, A_to_B, B_from_A] at hm; done)
  have fields : A = σ.A ∧ B = σ.B ∧ t = Authentication.payload σ.kab := by simpa [A_to_B, Authentication.payload] using hm
  have len : hs.length = 3 := by simpa [A_to_B] using step.checks.1
  match hs, len with
  | [u,v,w], _ =>
    have hp := step.prem _ (List.getElem_mem (n := 1) (by simp [A_to_B]))
    change _ ∧ es[v]? = some (.st (.user (Fact.StateA σ.A σ.B σ.kas σ.ta σ.kab))) at hp
    obtain ⟨n, hn, rfl⟩ := key_slot hr hp.2
    exact ⟨_, n, _, fields.2.2, hn, logged, rfl⟩

/-- Two initiator completions with identical agreed data consume the same
linear state produced alongside the initiator’s fresh session key. -/
theorem unique {es : List (Entry Fact Action)} (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D t : Bytes} {i j : Nat}
    (hi : ActionAt (build es) i (.user (Action.Commit_A A B t)))
    (hj : ActionAt (build es) j (.user (Action.Commit_A C D t))) : i = j := by
  obtain ⟨k, n, ri, ti, ni, ei, li⟩ := commit_slot hr hi
  obtain ⟨l, m, rj, tj, mj, ej, lj⟩ := commit_slot hr hj
  have eq := tuple_inj Authentication.sig_known rfl (xs := [pub "A",pub "B",k]) (ys := [pub "A",pub "B",l]) rfl (ti.symm.trans tj)
  have en : k = l := by simpa using eq
  obtain rfl := (freshValue_inj₂ (ni.symm.trans (en.trans mj))).1
  exact (hl _ _ 0 0 _ _ _ ei ej li lj).1

end WmFrogLowe.InitiatorUniqueness

namespace WmFrogLowe
open InitiatorUniqueness

theorem injectiveagreement_A_proof : injectiveagreement_A := by
  intro tr hr lin res A B t i hi
  have agreement := agreement_A_proof
  rcases agreement tr hr lin res A B t i hi with ⟨j,run,lt⟩ | compromised
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨es,rfl,hes⟩ := build_of_reachable trace_disjoint hr
    exact ne (unique hes ((linear_build trace_disjoint es).1 lin) hk hi)
  · exact .inr compromised

end WmFrogLowe
