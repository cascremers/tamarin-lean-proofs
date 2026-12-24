/-
  Design document §14 items 31 and 34, §16 (D70): `no_wrong`, `result_preserved`,
  `failure_progress` and `success_progress` of
  `examples/regression/trace/soundness-sapic-nested-destructor-progress.spthy`, on Tamarin's
  translation of the processes, without hypotheses.

  The three processes read an input `x` and evaluate a pair of destructor applications:
  `let y = <d(x), d('bad')>` (failure: `d('bad')` never reduces), `let y = <d(c(x)), d(c('b'))>`
  (success: both reduce), and the failure pattern again for `Omitted`. Tamarin's translation
  evaluates each destructor in a step of its own (`Let_…` facts); a step of the `then` branch
  matches `c(x.4)`, and each step of the `else` branch logs a restriction that the term is no
  `c(x)` (or, for a computed `destructor` value, no value at all).

  * `no_wrong`: `Wrong()` ends the `then` branch of the failure processes, which needs the
    stored `'bad'` to match `c(x.4)` (a public name is no function application), or the `else`
    branch of the success process, whose every step violates its restriction.
  * `result_preserved`: following `Result(x, y)` back through the `Let_…` facts, `y` is
    `<d10, d11>` with `c('b') = c(d11)` and `c(x) = c(d10)`, so `y = <x, 'b'>`.
  * `failure_progress`, `success_progress`: the progress restriction of the process's input
    (`ProgressFrom_1111(prog_1111)`, …) gives the step of one of its two ends. The end with
    `Wrong()` has no trace (`no_wrong`), and the other end consumes a fact that carries the same
    `prog_1111` and was stored after a `Started` step with that `prog_1111` (`back_…`); the kit's
    `unique_prog_1111` makes that step ours.
-/
import Distribution.examples.regression.trace.soundness_sapic_nested_destructor_progress.Theory
import Distribution.Shared.SAPIC.TraceLemmas

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicNestedDestructorProgress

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
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [Failure_0_11, inx_0_111, eventStartedfailure_0_1111, letydxdbad_1_11111, letydxdbad_3_11111, letydxdbad_5_11111, letydxdbad_7_11111, letydxdbad_9_11111, eventWrong_0_111111, letydxdbad_2_11111, letydxdbad_4_11111, letydxdbad_6_11111, letydxdbad_8_11111, letydxdbad_10_11111, eventFinishedfailure_0_111112, Success_0_12, inx_0_121, eventStartedsuccess_0_1211, letydcxdcb_1_12111, letydcxdcb_3_12111, letydcxdcb_5_12111, letydcxdcb_7_12111, letydcxdcb_9_12111, eventResultxy_0_121111, letydcxdcb_2_12111, letydcxdcb_4_12111, letydcxdcb_6_12111, letydcxdcb_8_12111, letydcxdcb_10_12111, eventWrong_0_121112, Init, Omitted_0_2, inx_0_21, eventOmittedx_0_211, letydxdbad_1_2111, letydxdbad_3_2111, letydxdbad_5_2111, letydxdbad_7_2111, letydxdbad_9_2111, eventWrong_0_21111, letydxdbad_2_2111, letydxdbad_4_2111, letydxdbad_6_2111, letydxdbad_8_2111, letydxdbad_10_2111] at $hm:ident; done)))

theorem no_wrong_proof : no_wrong := by
  intro tr h _ hr i hi
  obtain ⟨-, -, -, -, -, s2, s4, s6, s8, s10, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  · -- the `then` branch of the failure process
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_111111 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -⟩ := origin_Let_1111104 hes hu1
    obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    obtain ⟨p3, σ3, hs3, h3, -⟩ := origin_Let_1111103 hes hu2
    obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
    obtain ⟨p4, σ4, hs4, h4, -, e, -⟩ := origin_Let_1111102 hes hu3
    exact pub_ne_node e
  · -- the `else` branch of the success process: each of its steps violates its restriction
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    rcases origin_State_121112 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩ |
      ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
    · exact s2 _ _ (act_of_step trace_disjoint h' (by simp [letydcxdcb_2_12111]; rfl)) _ rfl
    · exact s4 _ _ (act_of_step trace_disjoint h' (by simp [letydcxdcb_4_12111]; rfl)) _ rfl
    · exact s6 _ (act_of_step trace_disjoint h' (by simp [letydcxdcb_6_12111])) _ rfl
    · exact s8 _ _ (act_of_step trace_disjoint h' (by simp [letydcxdcb_8_12111]; rfl)) _ rfl
    · exact s10 _ _ (act_of_step trace_disjoint h' (by simp [letydcxdcb_10_12111]; rfl)) _ rfl
  · -- the `then` branch of the omitted process
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_21111 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -⟩ := origin_Let_211104 hes hu1
    obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    obtain ⟨p3, σ3, hs3, h3, -⟩ := origin_Let_211103 hes hu2
    obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
    obtain ⟨p4, σ4, hs4, h4, -, e, -⟩ := origin_Let_211102 hes hu3
    exact pub_ne_node e
theorem result_preserved_proof : result_preserved := by
  intro tr h _ _ x y i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp [eventResultxy_0_121111] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, h1, -, -, -, e1x, e1y⟩ := origin_State_121111 hes hu
  obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
  obtain ⟨p2, σ2, hs2, h2, -, e2y, -, -, e2x, -, -⟩ := origin_Let_1211104 hes hu1
  obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
  obtain ⟨p3, σ3, hs3, h3, -, e3d11, -, -, e3x, e3d10⟩ := origin_Let_1211103 hes hu2
  obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
  obtain ⟨p4, σ4, hs4, h4, -, e4b, -, -, e4x, e4d10⟩ := origin_Let_1211102 hes hu3
  obtain ⟨u4, -, hu4, -⟩ := prem0_linear h4 rfl
  obtain ⟨p5, σ5, hs5, h5, -, e5d10, -, -, e5x⟩ := origin_Let_1211101 hes hu4
  obtain ⟨u5, -, hu5, -⟩ := prem0_linear h5 rfl
  obtain ⟨p6, σ6, hs6, h6, -, e6c, -, -, e6x⟩ := origin_Let_121111 hes hu5
  have hb : pub "b" = σ3.«x.4» := by simpa using (node_inj e4b).2
  have hx : σ6.«x.2» = σ5.«x.4» := by simpa using (node_inj e6c).2
  rw [← e1y, ← e2y, ← e3d11, ← hb, ← e3d10, ← e4d10, ← e5d10, ← hx, e6x, e5x, e4x, e3x,
    e2x, e1x]

/-! ## The failure process ends: `failure_progress`

  Each fact of the failure process's `let` (`Let_111111` … `Let_1111104`, `State_111112`) carries
  the fresh value `prog_1111` of the process's input, and was stored after the step of
  `Started('failure')` with the same `prog_1111`. -/

section Back

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- The step of `Started('failure')` with `prog_1111 = v`, before position `u`. -/
def StartedF (es : List (Entry Fact Action)) (v : Bytes) (u : Nat) : Prop :=
  ∃ p σ hs, StepAt rules es p eventStartedfailure_0_1111 σ hs ∧ σ.prog_1111 = v ∧
    p.length + eventStartedfailure_0_1111.nFresh < u

theorem back_Let_111111 {u : Nat} {a0 a1 v a3 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_111111 a0 a1 v a3)))) : StartedF es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, e, -⟩ := origin_Let_111111 hes hu
  exact ⟨p, σ, hs, h, e, by omega⟩

theorem back_Let_1111101 {u : Nat} {a0 a1 v a3 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_1111101 a0 a1 v a3)))) : StartedF es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, rfl, -⟩ := origin_Let_1111101 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_111111 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

theorem back_Let_1111102 {u : Nat} {a0 a1 v a3 a4 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_1111102 a0 a1 v a3 a4)))) : StartedF es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, rfl, -⟩ := origin_Let_1111102 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1111101 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

theorem back_Let_1111103 {u : Nat} {a0 a1 v a3 a4 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_1111103 a0 a1 v a3 a4)))) : StartedF es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, rfl, -⟩ := origin_Let_1111103 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1111102 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

theorem back_Let_1111104 {u : Nat} {a0 a1 v a3 a4 a5 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_1111104 a0 a1 v a3 a4 a5)))) : StartedF es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, rfl, -⟩ := origin_Let_1111104 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1111103 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

theorem back_State_111112 {u : Nat} {a0 v a2 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.State_111112 a0 v a2)))) : StartedF es v u := by
  rcases origin_State_111112 hes hu with ⟨p, σ, hs, h, rfl, -, rfl, -⟩ | ⟨p, σ, hs, h, rfl, -, rfl, -⟩ |
    ⟨p, σ, hs, h, rfl, -, rfl, -⟩ | ⟨p, σ, hs, h, rfl, -, rfl, -⟩ | ⟨p, σ, hs, h, rfl, -, rfl, -⟩
  · obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
    obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_111111 hes hst
    exact ⟨p', σ', hs', h', e, by omega⟩
  · obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
    obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1111101 hes hst
    exact ⟨p', σ', hs', h', e, by omega⟩
  · obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
    obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1111102 hes hst
    exact ⟨p', σ', hs', h', e, by omega⟩
  · obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
    obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1111103 hes hst
    exact ⟨p', σ', hs', h', e, by omega⟩
  · obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
    obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1111104 hes hst
    exact ⟨p', σ', hs', h', e, by omega⟩

end Back

theorem failure_progress_proof : failure_progress := by
  intro tr h hlin hr i hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pf, -⟩ := id hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  rotate_left
  · simp [eventStartedsuccess_0_1211] at hm
    exact absurd (pub_inj hm) (by decide)
  -- the input step of the failure process, with the fresh `prog_1111` of the `Started` step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p0, σ0, hs0, h0, -, -, e0, -⟩ := origin_State_1111 hes hu
  have hfrom := act_of_step trace_disjoint h0
    (a := Action.ProgressFrom_1111 (inx_0_111.prog_1111 (freshVec p0.length inx_0_111.nFresh)))
    (by simp [inx_0_111])
  rw [e0] at hfrom
  rcases pf _ _ hfrom with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- `ProgressTo_1111111` is logged with `Wrong()`, which no trace has
    obtain ⟨pW, rW, σW, hsW, hW, rfl, hmW⟩ := step_of trace_disjoint hes ht
    sapic_cases hW hmW
    exact (no_wrong_proof _ h hlin hr _
      (act_of_step trace_disjoint hW (a := Action.Wrong) (by simp [eventWrong_0_111111]))).elim
  · -- `ProgressTo_1111121` is logged with `Finished('failure')`, after our `Started` step
    obtain ⟨pF, rF, σF, hsF, hF, rfl, hmF⟩ := step_of trace_disjoint hes ht
    sapic_cases hF hmF
    simp [eventFinishedfailure_0_111112] at hmF
    obtain ⟨uF, huF, hstF, -⟩ := prem0_linear hF rfl
    obtain ⟨pk, σk, hsk, hk, ek, hlt⟩ := back_State_111112 hes hstF
    have hp := eventStartedfailure_0_1111.unique_prog_1111 hes hl hst hk (by rw [ek, hmF])
    refine ⟨_, act_of_step trace_disjoint hF (a := Action.Finished (pub "failure"))
      (by simp [eventFinishedfailure_0_111112]), ?_⟩
    omega

/-! ## The success process ends: `success_progress`

  As for the failure process, with the facts `Let_121111` … `Let_1211104`, `State_121111` of the
  success process and its fresh value `prog_1211`. -/

section BackS

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- The step of `Started('success')` with `prog_1211 = v`, before position `u`. -/
def StartedS (es : List (Entry Fact Action)) (v : Bytes) (u : Nat) : Prop :=
  ∃ p σ hs, StepAt rules es p eventStartedsuccess_0_1211 σ hs ∧ σ.prog_1211 = v ∧
    p.length + eventStartedsuccess_0_1211.nFresh < u

theorem back_Let_121111 {u : Nat} {a0 a1 v a3 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_121111 a0 a1 v a3)))) : StartedS es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, e, -⟩ := origin_Let_121111 hes hu
  exact ⟨p, σ, hs, h, e, by omega⟩

theorem back_Let_1211101 {u : Nat} {a0 a1 v a3 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_1211101 a0 a1 v a3)))) : StartedS es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, rfl, -⟩ := origin_Let_1211101 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_121111 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

theorem back_Let_1211102 {u : Nat} {a0 a1 v a3 a4 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_1211102 a0 a1 v a3 a4)))) : StartedS es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, rfl, -⟩ := origin_Let_1211102 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1211101 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

theorem back_Let_1211103 {u : Nat} {a0 a1 v a3 a4 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_1211103 a0 a1 v a3 a4)))) : StartedS es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, rfl, -⟩ := origin_Let_1211103 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1211102 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

theorem back_Let_1211104 {u : Nat} {a0 a1 v a3 a4 a5 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.Let_1211104 a0 a1 v a3 a4 a5)))) : StartedS es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, -, rfl, -⟩ := origin_Let_1211104 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1211103 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

theorem back_State_121111 {u : Nat} {a0 v a2 a3 : Bytes}
    (hu : es[u]? = some (.st (.user (Fact.State_121111 a0 v a2 a3)))) : StartedS es v u := by
  obtain ⟨p, σ, hs, h, rfl, -, rfl, -⟩ := origin_State_121111 hes hu
  obtain ⟨u', hu', hst, -⟩ := prem0_linear h rfl
  obtain ⟨p', σ', hs', h', e, hlt⟩ := back_Let_1211104 hes hst
  exact ⟨p', σ', hs', h', e, by omega⟩

end BackS

theorem success_progress_proof : success_progress := by
  intro tr h hlin hr i hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ps, -⟩ := id hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  · simp [eventStartedfailure_0_1111] at hm
    exact absurd (pub_inj hm) (by decide)
  -- the input step of the success process, with the fresh `prog_1211` of the `Started` step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p0, σ0, hs0, h0, -, -, e0, -⟩ := origin_State_1211 hes hu
  have hfrom := act_of_step trace_disjoint h0
    (a := Action.ProgressFrom_1211 (inx_0_121.prog_1211 (freshVec p0.length inx_0_121.nFresh)))
    (by simp [inx_0_121])
  rw [e0] at hfrom
  rcases ps _ _ hfrom with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- `ProgressTo_1211111` is logged with `Result(x, y)`, after our `Started` step
    obtain ⟨pF, rF, σF, hsF, hF, rfl, hmF⟩ := step_of trace_disjoint hes ht
    sapic_cases hF hmF
    simp [eventResultxy_0_121111] at hmF
    obtain ⟨uF, huF, hstF, -⟩ := prem0_linear hF rfl
    obtain ⟨pk, σk, hsk, hk, ek, hlt⟩ := back_State_121111 hes hstF
    have hp := eventStartedsuccess_0_1211.unique_prog_1211 hes hl hst hk (by rw [ek, hmF])
    refine ⟨_, _, _, act_of_step trace_disjoint hF (a := Action.Result σF.«x.2» σF.«y.2»)
      (by simp [eventResultxy_0_121111]), ?_⟩
    omega
  · -- `ProgressTo_1211121` is logged with `Wrong()`, which no trace has
    obtain ⟨pW, rW, σW, hsW, hW, rfl, hmW⟩ := step_of trace_disjoint hes ht
    sapic_cases hW hmW
    exact (no_wrong_proof _ h hlin hr _
      (act_of_step trace_disjoint hW (a := Action.Wrong) (by simp [eventWrong_0_121112]))).elim

end SoundnessSapicNestedDestructorProgress
