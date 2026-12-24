/-
  Design document §14 item 31, §16 (D70): `matching_pair_never_fails` of
  `examples/regression/trace/soundness-sapic-let-match-else.spthy`, on Tamarin's translation of
  the process `in(y); in(m); let <x, =y> = m in event Then(x, y) else event Else(m, y)`, without
  hypotheses.

  `Else(m, y)` follows the step of the `else` branch (`letxym_2_11`), which logs
  `Restr_letxym_2_11_1(y, m)`; its restriction says that `m` is no pair `<x, y>`. With
  `m = <a, b>` and `y = b`, `<a, b>` is one.
-/
import Distribution.examples.regression.trace.soundness_sapic_let_match_else.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicLetMatchElse

#tamarin_disjointness

#sapic_origin_kit

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, iny_0_, inm_0_1, letxym_0_11, letxym_1_11, letxym_2_11, eventThenxy_0_111, p_0_1111, eventElsemy_0_112, p_0_1121] at $hm:ident; done)))

theorem matching_pair_never_fails_proof : matching_pair_never_fails := by
  intro tr h _ hr a b i hi
  obtain ⟨hlet, -, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventElsemy_0_112, List.mem_singleton, Action.Else.injEq] at hm
  obtain ⟨u, hu, hstu, -⟩ := prem0_linear hst rfl
  obtain ⟨pE, σE, hsE, hstE, rfl, em, ey⟩ := origin_State_112 hes hstu
  have := hlet _ _ _ (act_of_step trace_disjoint hstE (a := Action.Restr_letxym_2_11_1 σE.«y.1» σE.«m.1»)
    (by simp [letxym_2_11])) a
  rw [em, ey, ← hm.1, ← hm.2] at this
  exact this rfl

end SoundnessSapicLetMatchElse
