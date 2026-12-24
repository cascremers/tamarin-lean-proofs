/-
  Design document §14 item 31 (D99): `intuitiveTest` of
  `examples/sapic/fast/feature-ass-immediate/test-all.spthy`, on Tamarin's translation of the process
  `new x; out(x); event A(); in(x, =x); event B()`.

  `B` is logged by `eventB_0_1111`, after an input that stored `Let_1111(x, x)`: either the private
  receive `inxx_0_111`, which consumes a `Message` that no rule stores, or the public input
  `inxx_2_111` (`ChannelIn(<x, x'>)`), which comes after `eventA_0_11` along the state facts. That
  `eventA_0_11` step is the one that logged the given `A`: both go back, by linearity, to the step
  `newx_0_` that consumed the `State_()` of `Init`, which runs once (`single_session`). The restriction
  `in_event` gives a `K(<x, x'>)` before the input, after which no `Event()` (logged with `A`)
  happened before the input; so it is between `A` and `B`.
-/
import Distribution.examples.sapic.fast.feature_ass_immediate.test_all.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace AssImmediateTestAll

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init newx_0_ outx_0_1 eventA_0_11 inxx_0_111 inxx_1_111 inxx_2_111 inxx_3_111 eventB_0_1111 p_0_11111

/-- **Two steps of `eventA_0_11` are one step**: along the state facts, both go back to the
    `State_()` of `Init`, which runs once. -/
theorem eventA_once {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hss : single_session (build es)) {p1 p2 : List (Entry Fact Action)} {σ1 σ2 : eventA_0_11.Vars}
    {hs1 hs2 : List Nat} (h1 : StepAt rules es p1 eventA_0_11 σ1 hs1)
    (h2 : StepAt rules es p2 eventA_0_11 σ2 hs2) : p1.length = p2.length := by
  obtain ⟨u1, -, hu1, hl1⟩ := step_prem h1 0 rfl
  obtain ⟨u2, -, hu2, hl2⟩ := step_prem h2 0 rfl
  obtain ⟨pO1, σO1, hsO1, hO1, rfl, -⟩ := origin_State_11 hes hu1
  obtain ⟨pO2, σO2, hsO2, hO2, rfl, -⟩ := origin_State_11 hes hu2
  obtain ⟨v1, -, hv1, hlv1⟩ := step_prem hO1 0 rfl
  obtain ⟨v2, -, hv2, hlv2⟩ := step_prem hO2 0 rfl
  obtain ⟨pN1, σN1, hsN1, hN1, rfl, -⟩ := origin_State_1 hes hv1
  obtain ⟨pN2, σN2, hsN2, hN2, rfl, -⟩ := origin_State_1 hes hv2
  obtain ⟨w1, -, hw1, hlw1⟩ := step_prem hN1 0 rfl
  obtain ⟨w2, -, hw2, hlw2⟩ := step_prem hN2 0 rfl
  obtain ⟨pI1, σI1, hsI1, hI1, rfl⟩ := origin_State_ hes hw1
  obtain ⟨pI2, σI2, hsI2, hI2, rfl⟩ := origin_State_ hes hw2
  have e := hss _ _ ⟨step_act trace_disjoint hI1 0 rfl, step_act trace_disjoint hI2 0 rfl⟩
  rw [show pI1.length + Init.nFresh + 1 + 0 = pI2.length + Init.nFresh + 1 + 0 by omega] at hlw1
  have eN := (same_step_consume rule_names_nodup hl hN1 hN2 (hlw1 rfl) (hlw2 rfl)).1
  rw [show pN1.length + newx_0_.nFresh + 1 + 0 = pN2.length + newx_0_.nFresh + 1 + 0 by omega] at hlv1
  have eO := (same_step_consume rule_names_nodup hl hO1 hO2 (hlv1 rfl) (hlv2 rfl)).1
  rw [show pO1.length + outx_0_1.nFresh + 1 + 0 = pO2.length + outx_0_1.nFresh + 1 + 0 by omega] at hl1
  exact (same_step_consume rule_names_nodup hl h1 h2 (hl1 rfl) (hl2 rfl)).1

theorem intuitiveTest_proof : intuitiveTest := by
  intro tr hr hlin hres a b ⟨ha, hb⟩
  obtain ⟨hss, hie, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes ha
  rule_cases mem_rules hA.mem at haA
  obtain ⟨pB, rB, σB, hsB, hB, rfl, haB⟩ := act_step trace_disjoint hes hb
  rule_cases mem_rules hB.mem at haB
  obtain ⟨u, hu1, hu, -⟩ := step_prem hB 0 rfl
  -- the step that stored `State_1111(x)` consumed a `Let_1111(x, x)`, stored before it
  obtain ⟨pS, hpS, x, v, hv1, hv⟩ : ∃ pS : List (Entry Fact Action), pS.length < u ∧ ∃ x v, v < pS.length ∧
      es[v]? = some (.st (.user (Fact.Let_1111 x x))) := by
    rcases origin_State_1111 hes hu with ⟨pS, σS, hsS, hS, rfl, -⟩ | ⟨pS, σS, hsS, hS, rfl, -⟩
    · obtain ⟨v, hv1, hv, -⟩ := step_prem hS 0 rfl
      exact ⟨pS, by simp [inxx_1_111], _, v, hv1, hv⟩
    · obtain ⟨v, hv1, hv, -⟩ := step_prem hS 0 rfl
      exact ⟨pS, by simp [inxx_3_111], _, v, hv1, hv⟩
  rcases origin_Let_1111 hes hv with ⟨pM, σM, hsM, hM, rfl, -⟩ | ⟨pC, σC, hsC, hC, rfl, -⟩
  · obtain ⟨m, -, hm, -⟩ := step_prem hM 1 rfl
    exact (origin_Message hes hm).elim
  obtain ⟨w, hw1, hw, -⟩ := step_prem hC 0 rfl
  obtain ⟨pA', σA', hsA', hA', rfl, -⟩ := origin_State_111 hes hw
  have eA := eventA_once hes hl hss hA' hA
  obtain ⟨t2, ⟨⟨hk, h23⟩, hev⟩, -⟩ := hie _ _ (step_act trace_disjoint hC 0 rfl)
  have e0 : eventA_0_11.nFresh = 0 := rfl
  have e1 : inxx_2_111.nFresh = 0 := rfl
  have e3 : eventB_0_1111.nFresh = 0 := rfl
  rcases hev _ (step_act trace_disjoint hA 1 rfl) with h | h
  · exact ⟨t2, _, ⟨hk, h⟩, by omega⟩
  · omega

end AssImmediateTestAll
