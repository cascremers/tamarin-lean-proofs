/-
  Design document §14 items 31 and 34, §16 (D70): `no_wrong` and `values` of
  `examples/regression/sapic/sapic-let-macros.spthy`, on Tamarin's translation of the processes,
  without hypotheses.

  The theory's processes evaluate `let` bindings with macros and destructors (`d(c(x)) = x`);
  Tamarin's translation evaluates each destructor in a step of its own (`Let_…` facts), whose
  `then` step matches `c(x.12)` and whose `else` steps log a restriction that the term is no
  `c(x)` (or no value at all).

  * `no_wrong`: `Wrong()` ends the `else` branches of `Pattern`, `PatternMacro`, `Evaluation`
    and `Argument`, whose every step violates its restriction, and the `then` branch of
    `Failing`, which needs the stored `'bad'` to match `c(x.12)` (a public name is no function
    application).
  * `values`: following `Result(label, y, expected)` back through the `Let_…` facts, the matched
    pattern (`<y, 'tag'>`, `c(x.12)`) is the stored value, so `y` is the expected one; the other
    `Result` events log equal terms.
-/
import Distribution.examples.regression.sapic.sapic_let_macros.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SapicLetMacros

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

#sapic_origin_kit

/-- A public name is no function application (such as `c(x)`). -/
theorem pub_ne_node {s f : String} {args : List Bytes} : pub s ≠ node f args := fun h => by
  have := view_none_of_pub bytes_disjoint (isPub_pub s)
  rw [h, node_view] at this
  cases this

set_option hygiene false in
/-- The step of an action `hm`: a case split over the theory's rules, closing those without it. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Init, p_0_, p_0_1, p_0_11, p_0_111, p_0_1111, p_0_11111, p_0_111111, p_0_1111111, p_0_11111111, p_0_111111111, Root_0_1111111111, eventResultrootoktagoktag_0_11111111111, p_0_111111111111, Nested_0_1111111112, eventResultnestedoktagtailoktagtail_0_11111111121, p_0_111111111211, Pattern_0_111111112, letytagoktag_0_1111111121, letytagoktag_1_1111111121, letytagoktag_2_1111111121, eventResultpatternyok_0_11111111211, p_0_111111112111, eventWrong_0_11111111212, p_0_111111112121, PatternMacro_0_11111112, letytagoktag_0_111111121, letytagoktag_1_111111121, letytagoktag_2_111111121, eventResultpatternmacroyok_0_1111111211, p_0_11111112111, eventWrong_0_1111111212, p_0_11111112121, Composed_0_1111112, eventResultcomposedoktagtagoktagtag_0_11111121, p_0_111111211, Evaluation_0_111112, letydcdcok_0_1111121, letydcdcok_1_1111121, letydcdcok_2_1111121, letydcdcok_3_1111121, letydcdcok_4_1111121, letydcdcok_5_1111121, letydcdcok_6_1111121, letydcdcok_7_1111121, letydcdcok_8_1111121, eventResultevaluationyok_0_11111211, p_0_111112111, eventWrong_0_11111212, p_0_111112121, Argument_0_11112, letydcoktag_0_111121, letydcoktag_1_111121, letydcoktag_2_111121, letydcoktag_3_111121, letydcoktag_4_111121, eventResultargumentyoktag_0_1111211, p_0_11112111, eventWrong_0_1111212, p_0_11112121, Discarded_0_1112, eventResultdiscardedokok_0_11121, p_0_111211, Failing_0_112, letydbadtag_0_1121, letydbadtag_1_1121, letydbadtag_2_1121, letydbadtag_3_1121, letydbadtag_4_1121, letydbadtag_5_1121, letydbadtag_6_1121, eventWrong_0_11211, p_0_112111, eventFaileddestructor_0_11212, p_0_112121, Undefined_0_12, eventFailedundefined_0_121, p_0_1211, Typed_0_2, inxbitstring_0_21, eventResulttypedxbitstringtagxbitstringtag_0_211, p_0_2111] at $hm:ident; done)))

theorem no_wrong_proof : no_wrong := by
  intro tr h _ hr i hi
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  · -- `Pattern()`: the `else` branch of `let <y, 'tag'> = <'ok', 'tag'>`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p', σ', hs', h', -⟩ := origin_State_11111111212 hes hu
    exact r1 _ (act_of_step trace_disjoint h' (by simp [letytagoktag_2_1111111121])) _ rfl
  · -- `PatternMacro()`: the same
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p', σ', hs', h', -⟩ := origin_State_1111111212 hes hu
    exact r2 _ (act_of_step trace_disjoint h' (by simp [letytagoktag_2_111111121])) _ rfl
  · -- `Evaluation()`: the `else` steps of `let y = d(c(d(c('ok'))))`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    rcases origin_State_11111212 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩ |
      ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
    · exact r3 _ (act_of_step trace_disjoint h' (by simp [letydcdcok_2_1111121])) _ rfl
    · exact r4 _ _ (act_of_step trace_disjoint h' (by simp [letydcdcok_4_1111121]; rfl)) _ rfl
    · exact r5 _ _ (act_of_step trace_disjoint h' (by simp [letydcdcok_6_1111121]; rfl)) _ rfl
    · exact r6 _ _ (act_of_step trace_disjoint h' (by simp [letydcdcok_8_1111121]; rfl)) _ rfl
  · -- `Argument()`: the `else` steps of `let y = d(c(<'ok', 'tag'>))`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    rcases origin_State_1111212 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
    · exact r7 _ (act_of_step trace_disjoint h' (by simp [letydcoktag_2_111121])) _ rfl
    · exact r8 _ _ (act_of_step trace_disjoint h' (by simp [letydcoktag_4_111121]; rfl)) _ rfl
  · -- `Failing()`: the `then` branch of `let y = <d('bad'), 'tag'>` needs `'bad'` to be `c(x)`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_11211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -⟩ := origin_Let_112102 hes hu1
    obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    obtain ⟨p3, σ3, hs3, h3, -⟩ := origin_Let_112101 hes hu2
    obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
    obtain ⟨p4, σ4, hs4, h4, -, e⟩ := origin_Let_11211 hes hu3
    exact pub_ne_node e

theorem values_proof : values := by
  intro tr h _ _ label y expected i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  all_goals simp [eventResultrootoktagoktag_0_11111111111, eventResultnestedoktagtailoktagtail_0_11111111121,
    eventResultpatternyok_0_11111111211, eventResultpatternmacroyok_0_1111111211,
    eventResultcomposedoktagtagoktagtag_0_11111121, eventResultevaluationyok_0_11111211,
    eventResultargumentyoktag_0_1111211, eventResultdiscardedokok_0_11121,
    eventResulttypedxbitstringtagxbitstringtag_0_211] at hm
  all_goals obtain ⟨-, rfl, rfl⟩ := hm
  all_goals try rfl
  · -- `Pattern()`: `<y, 'tag'>` matched the stored `<'ok', 'tag'>`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_11111111211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -, e2⟩ := origin_Let_11111111211 hes hu1
    have := (node_inj e2).2
    simp only [List.cons.injEq] at this
    rw [← e1, ← this.1]
  · -- `PatternMacro()`: the same
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_1111111211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -, e2⟩ := origin_Let_1111111211 hes hu1
    have := (node_inj e2).2
    simp only [List.cons.injEq] at this
    rw [← e1, ← this.1]
  · -- `Evaluation()`: `y = d(c(d(c('ok'))))`, both destructors reduced by matching `c(x.12)`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_11111211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -, e2⟩ := origin_Let_111112103 hes hu1
    obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    obtain ⟨p3, σ3, hs3, h3, -, e3c, -⟩ := origin_Let_111112102 hes hu2
    obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
    obtain ⟨p4, σ4, hs4, h4, -, e4⟩ := origin_Let_111112101 hes hu3
    obtain ⟨u4, -, hu4, -⟩ := prem0_linear h4 rfl
    obtain ⟨p5, σ5, hs5, h5, -, e5c⟩ := origin_Let_11111211 hes hu4
    have h3' : σ3.«destructor.14» = σ2.«x.12» := by simpa using (node_inj e3c).2
    have h5' : pub "ok" = σ4.«x.12» := by simpa using (node_inj e5c).2
    rw [← e1, ← e2, ← h3', ← e4, ← h5']
  · -- `Argument()`: `y = d(c(<'ok', 'tag'>))`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_1111211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -, e2⟩ := origin_Let_11112101 hes hu1
    obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    obtain ⟨p3, σ3, hs3, h3, -, e3c⟩ := origin_Let_1111211 hes hu2
    have h3' := (node_inj e3c).2
    simp only [List.cons.injEq, and_true] at h3'
    rw [← e1, ← e2, ← h3']


end SapicLetMacros
