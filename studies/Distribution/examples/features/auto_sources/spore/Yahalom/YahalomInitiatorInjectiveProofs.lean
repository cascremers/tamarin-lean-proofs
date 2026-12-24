import Distribution.examples.features.auto_sources.spore.Yahalom.Theory
import Distribution.examples.features.auto_sources.spore.Yahalom.YahalomInitiatorAgreementProofs
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Yahalom.InitiatorUniqueness

set_option hygiene false in
local macro "select_state_rule" : tactic =>
  `(tactic| (
  rcases mem_rules step.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, Reveal_Longterm_Key, Reveal_Shortterm_Key, A_1, B_1, S_1, A_2, B_2] at hm; done)))

#tamarin_disjointness

private theorem nonce_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {u : Nat} {A B na : Bytes} (stored : es[u]? = some (.st (.user (Fact.StateA1 A B na)))) :
    ∃ n, na = freshValue n ∧ u = n + 2 := by
  obtain ⟨pre, r, σ, hs, c, hc, step, eq, rfl⟩ := fact_origin hr stored
  have hm := List.getElem_mem hc
  rw [eq] at hm
  select_state_rule
  have hc0 : c = 0 := by
    have hh : c < 1 := by simpa [A_1] using hc
    omega
  subst hc0
  have fields : Fact.StateA1 σ.A σ.B (freshValue pre.length) = Fact.StateA1 A B na := by
    simpa [A_1, A_1.na, freshVec_get] using eq
  have vals := Fact.StateA1.inj fields
  exact ⟨pre.length, vals.2.2.symm, by change pre.length + 1 + 1 + 0 = _; omega⟩

private theorem commit_slot {es : List (Entry Fact Action)} (hr : ReachableE rules es)
    {i : Nat} {A B t : Bytes} (seen : ActionAt (build es) i (.user (Action.CommitA A B t))) :
    ∃ (na nb : Bytes) (n : Nat) (ri : RuleInstance Action), t = ⟪na,nb⟫ ∧ na = freshValue n ∧
      es[i]? = some (.ev ri) ∧ ri.linear[0]? = some (n+2) := by
  obtain ⟨ri, logged, mem⟩ := (actionAt_build trace_disjoint es i _).1 seen
  obtain ⟨pre, r, σ, hs, step, pos, rfl, hm⟩ := user_action_origin hr logged mem
  select_state_rule
  have fields : A = σ.xA ∧ B = σ.xB ∧ t = ⟪σ.na,σ.xnb⟫ := by simpa [A_2] using hm
  have len : hs.length = 3 := by simpa [A_2] using step.checks.1
  match hs, len with
  | [u,v,w], _ =>
    have hp := step.prem _ (List.getElem_mem (n := 0) (by simp [A_2]))
    change _ ∧ es[u]? = some (.st (.user (Fact.StateA1 σ.xA σ.xB σ.na))) at hp
    obtain ⟨n, hn, rfl⟩ := nonce_slot hr hp.2
    exact ⟨_, _, n, _, fields.2.2, hn, logged, rfl⟩

/-- Two initiator completions with identical agreed data consume the same
linear state produced alongside the initiator's fresh nonce. -/
theorem unique {es : List (Entry Fact Action)} (hr : ReachableE rules es) (hl : LinearE es)
    {A B C D t : Bytes} {i j : Nat}
    (hi : ActionAt (build es) i (.user (Action.CommitA A B t)))
    (hj : ActionAt (build es) j (.user (Action.CommitA C D t))) : i = j := by
  obtain ⟨na, nb, n, ri, ti, ni, ei, li⟩ := commit_slot hr hi
  obtain ⟨ma, mb, m, rj, tj, mj, ej, lj⟩ := commit_slot hr hj
  have eq := tuple_inj InitiatorAgreement.sig_known rfl (xs := [na,nb]) (ys := [ma,mb]) rfl (ti.symm.trans tj)
  have en : na = ma := (List.cons.inj eq).1
  obtain rfl := (freshValue_inj₂ (ni.symm.trans (en.trans mj))).1
  exact (hl _ _ 0 0 _ _ _ ei ej li lj).1

end Yahalom.InitiatorUniqueness

namespace Yahalom

theorem injectiveagreement_A_proof : injectiveagreement_A := by
  intro tr hr lin res A B t i hi
  rcases noninjectiveagreement_A_proof tr hr lin res A B t i hi with ⟨j, run, lt⟩ | compromised
  · refine .inl ⟨j, run, lt, ?_⟩
    rintro ⟨C,D,k,hk,ne⟩
    obtain ⟨es,rfl,hes⟩ := build_of_reachable InitiatorUniqueness.trace_disjoint hr
    exact ne (InitiatorUniqueness.unique hes ((linear_build InitiatorUniqueness.trace_disjoint es).1 lin) hk hi)
  · exact .inr compromised

end Yahalom
