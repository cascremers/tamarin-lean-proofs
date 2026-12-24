import Distribution.examples.features.auto_sources.spore.Denning_Sacco_SK_Lowe.DenningSaccoLoweResponderOrigin
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace DenningSaccoLoweAuth.ResponderUniqueness

#tamarin_disjointness

private theorem nonce_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {u : Nat} {A B key na : Bytes} (stored : es[u]? = some (.st (.user (Fact.StateB B A key na)))) :
    ∃ n, na = freshValue n ∧ u = n + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, step, eq, rfl⟩ := fact_origin hr stored
  have hm := List.getElem_mem hc
  rw [eq] at hm
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, Reveal_Shortterm_Key, A_1, S_1, A_2, B_1, A_3, B_2] at hm; done)
  have hc0 : c = 0 := by
    have hh : c < 1 := by simpa [B_1] using hc
    omega
  subst hc0
  have fields : Fact.StateB σ.B σ.yA σ.ykab (freshValue pre.length) = Fact.StateB B A key na := by
    simpa [B_1, B_1.nb, freshVec_get] using eq
  have vals := Fact.StateB.inj fields
  exact ⟨pre.length, vals.2.2.2.symm, by change pre.length + 1 + 1 + 0 = _; omega⟩

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {i : Nat} {A B t : Bytes} (seen : ActionAt (build es) i (.user (Action.CommitB A B t))) :
    ∃ (na nb : Bytes) (n : Nat) (ri : RuleInstance Action), t = ⟪na,nb⟫ ∧ nb = freshValue n ∧
      es[i]? = some (.ev ri) ∧ ri.linear[0]? = some (n+2) := by
  obtain ⟨ri, logged, mem⟩ := (actionAt_build trace_disjoint es i _).1 seen
  obtain ⟨pre, r, σ, hs, step, pos, rfl, hm⟩ := user_action_origin hr logged mem
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, Reveal_Shortterm_Key, A_1, S_1, A_2, B_1, A_3, B_2] at hm; done)
  have fields : A = σ.B ∧ B = σ.A ∧ t = ⟪σ.ykab,σ.nb⟫ := by simpa [B_2] using hm
  have len : hs.length = 2 := by simpa [B_2] using step.checks.1
  match hs, len with
  | [u,v], _ =>
    have hp := step.prem _ (List.getElem_mem (n := 0) (by simp [B_2]))
    change _ ∧ es[u]? = some (.st (.user (Fact.StateB σ.B σ.A σ.ykab σ.nb))) at hp
    obtain ⟨n, hn, rfl⟩ := nonce_slot hr hp.2
    exact ⟨_, _, n, _, fields.2.2, hn, logged, rfl⟩

/-- Two responder completions with identical agreed data consume the same
linear state produced alongside the responder's fresh nonce. -/
private theorem unique {es : List (Entry Fact Action)} (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D t : Bytes} {i j : Nat}
    (hi : ActionAt (build es) i (.user (Action.CommitB A B t)))
    (hj : ActionAt (build es) j (.user (Action.CommitB C D t))) : i = j := by
  obtain ⟨na, nb, n, ri, ti, ni, ei, li⟩ := commit_slot hr hi
  obtain ⟨ma, mb, m, rj, tj, mj, ej, lj⟩ := commit_slot hr hj
  have eq := tuple_inj DenningSaccoLoweAuth.sig_known rfl (xs := [na,nb]) (ys := [ma,mb]) rfl (ti.symm.trans tj)
  have en : nb = mb := (List.cons.inj (List.cons.inj eq).2).1
  obtain rfl := (freshValue_inj₂ (ni.symm.trans (en.trans mj))).1
  exact (hl _ _ 0 0 _ _ _ ei ej li lj).1

theorem authenticated : injectiveagreement_B := by
  intro tr hr lin res A B t i hi
  have agreement := DenningSaccoLoweAuth.matched_B
  rcases agreement tr hr lin res A B t i hi with ⟨j,run,lt⟩ | compromised
  · refine .inl ⟨j,run,lt,?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨es,rfl,hes⟩ := build_of_reachable trace_disjoint hr
    exact ne (unique hes ((linear_build trace_disjoint es).1 lin) hk hi)
  · exact .inr compromised

end DenningSaccoLoweAuth.ResponderUniqueness
