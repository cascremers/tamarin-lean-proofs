/-
  Design document §14 item 31 (D99): `A_exclusive` and `B_exclusive` of
  `examples/sapic/fast/basic/ndc-two-replications.spthy`, on Tamarin's translation of the process
  `(!event A()) + (!event B())` with progress.

  `A` is logged by `eventA_0_11`, whose `State_11` a step of `p_1_1` stored from the persistent
  `!Semistate_11()` of the step `p_0_1`; likewise `B` goes back to a step of `p_0_2`. Both `p_0_1`
  and `p_0_2` consume the `State_()` that `Init` stores, and `Init` runs once (`single_session`): by
  linearity they are one step, of one rule.
-/
import Distribution.examples.sapic.fast.basic.ndc_two_replications.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace NDCTwoReplications

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] MessageIDRule Init p_0_1 p_0_2 p_1_1 eventA_0_11 p_1_2 eventB_0_21

/-- **`A` and `B` are not both logged.** -/
theorem not_both {tr : ExecTrace} (hr : tr.Reachable transition) (hlin : Linear Action tr)
    (hres : Restrictions tr) {t1 t2 : Nat} (h1 : ActionAt tr t1 (LAction.user Action.A))
    (h2 : ActionAt tr t2 (LAction.user Action.B)) : False := by
  obtain ⟨hss, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes h1
  rule_cases mem_rules hA.mem at haA
  obtain ⟨pB, rB, σB, hsB, hB, rfl, haB⟩ := act_step trace_disjoint hes h2
  rule_cases mem_rules hB.mem at haB
  obtain ⟨u1, -, hu1, -⟩ := step_prem hA 0 rfl
  obtain ⟨u2, -, hu2, -⟩ := step_prem hB 0 rfl
  obtain ⟨pS1, σS1, hsS1, hS1, rfl, -⟩ := origin_State_11 hes hu1
  obtain ⟨pS2, σS2, hsS2, hS2, rfl, -⟩ := origin_State_21 hes hu2
  obtain ⟨v1, -, hv1, -⟩ := step_prem hS1 0 rfl
  obtain ⟨v2, -, hv2, -⟩ := step_prem hS2 0 rfl
  obtain ⟨pP1, σP1, hsP1, hP1, rfl⟩ := origin_Semistate_11 hes hv1
  obtain ⟨pP2, σP2, hsP2, hP2, rfl⟩ := origin_Semistate_21 hes hv2
  obtain ⟨w1, -, hw1, hl1⟩ := step_prem hP1 0 rfl
  obtain ⟨w2, -, hw2, hl2⟩ := step_prem hP2 0 rfl
  obtain ⟨pI1, σI1, hsI1, hI1, rfl⟩ := origin_State_ hes hw1
  obtain ⟨pI2, σI2, hsI2, hI2, rfl⟩ := origin_State_ hes hw2
  have e := hss _ _ ⟨step_act trace_disjoint hI1 0 rfl, step_act trace_disjoint hI2 0 rfl⟩
  rw [show pI1.length + Init.nFresh + 1 + 0 = pI2.length + Init.nFresh + 1 + 0 by omega] at hl1
  have := congrArg Rule.name (same_step_consume rule_names_nodup hl hP1 hP2 (hl1 rfl) (hl2 rfl)).2
  simp at this

theorem A_exclusive_proof : A_exclusive :=
  fun _ hr hlin hres ⟨_, h1⟩ ⟨_, h2⟩ => not_both hr hlin hres h1 h2

theorem B_exclusive_proof : B_exclusive :=
  fun _ hr hlin hres ⟨_, h2⟩ ⟨_, h1⟩ => not_both hr hlin hres h1 h2

end NDCTwoReplications
