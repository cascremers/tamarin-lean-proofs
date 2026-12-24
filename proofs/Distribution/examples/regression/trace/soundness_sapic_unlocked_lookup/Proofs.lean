/-
  Design document §14 item 31, §16 (D70): `stored_value` and `present` of
  `examples/regression/trace/soundness-sapic-unlocked-lookup.spthy`, on Tamarin's translation of
  the process `new s; insert s,'0'; lookup s as w in event B(w) else event NB()`, without
  hypotheses.

  `B(w)` follows the successful lookup, which logs `IsIn(s, w)`: by `set_in` an `Insert(s, w)`
  comes before it, and the only insert is that of `'0'`. `NB()` follows the failed lookup, which
  logs `IsNotSet(s)` after `insert s,'0'`, which `set_notin` excludes.
-/
import Distribution.examples.regression.trace.soundness_sapic_unlocked_lookup.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicUnlockedLookup

#tamarin_disjointness

#sapic_origin_kit

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, news_0_, newStateChannelchannel_0_1, inserts_0_11, lookupsasw_0_111, lookupsasw_1_111, eventBw_0_1111, p_0_11111, eventNB_0_1112, p_0_11121] at $hm:ident; done)))

theorem stored_value_proof : stored_value := by
  intro tr h _ hr w i hi
  obtain ⟨hin, -, -, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventBw_0_1111, List.mem_singleton, Action.B.injEq] at hm
  subst hm
  obtain ⟨u, hu, hstu, -⟩ := prem0_linear hst rfl
  obtain ⟨pL, σL, hsL, hstL, rfl, -, -, ew⟩ := origin_State_1111 hes hstu
  obtain ⟨t2, ⟨hins, -⟩, -⟩ := hin _ _ _ (act_of_step trace_disjoint hstL
    (a := Action.IsIn σL.«s.1» σL.«w.1») (by simp [lookupsasw_0_111]))
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of trace_disjoint hes hins
  sapic_cases hst2 hm2
  simp only [inserts_0_11, List.mem_singleton, Action.Insert.injEq] at hm2
  rw [← ew, hm2.2]

theorem present_proof : present := by
  intro tr h _ hr i hi
  obtain ⟨-, hnotin, -, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  obtain ⟨u, hu, hstu, -⟩ := prem0_linear hst rfl
  obtain ⟨pN, σN, hsN, hstN, rfl, -⟩ := origin_State_1112 hes hstu
  obtain ⟨u1, hu1, hstu1, -⟩ := prem0_linear hstN rfl
  obtain ⟨p0, σ0, hs0, hst0, rfl, -, e0⟩ := origin_State_111 hes hstu1
  have a0 := act_of_step trace_disjoint hst0 (a := Action.Insert σ0.«s.1» (pub "0")) (by simp [inserts_0_11])
  rw [e0] at a0
  have := hnotin _ _ (act_of_step trace_disjoint hstN (a := Action.IsNotSet σN.«s.1») (by simp [lookupsasw_1_111]))
    _ _ a0
  simp only [lookupsasw_1_111, inserts_0_11] at this hu1
  omega

end SoundnessSapicUnlockedLookup
