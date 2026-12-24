/-
  Design document §14 item 31 (D99): `A_excludesBC`, `B_excludesAC`, `C_excludesAC` and
  `oneEventAlways` of `examples/sapic/fast/basic/ndc-nested.spthy`, on Tamarin's translation of the
  process `event A() + (event B() + event C())` with progress.

  Each event is logged by a step that consumes the `State_` fact that `Init` stores, and `Init` runs
  once (`single_session`): two of these steps consume the same fact, so by linearity they are one
  (`state_once`). One event always happens: `Init` logs `ProgressFrom_(prog)`, and the progress
  restriction gives `ProgressTo_11`, `ProgressTo_211` or `ProgressTo_221`, logged with `A`, `B` or
  `C`.
-/
import Distribution.examples.sapic.fast.basic.ndc_nested.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace nestedNDC

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] MessageIDRule Init eventA_0_1 eventB_0_21 eventC_0_22

/-- **Two steps that consume `State_` (premise 0) are one step**: `Init` stores it once. -/
theorem state_once {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hss : single_session (build es))
    {p1 p2 : List (Entry Fact Action)} {r1 r2 : Rule Fact Action} {σ1 : r1.Vars} {σ2 : r2.Vars}
    {hs1 hs2 : List Nat} (h1 : StepAt rules es p1 r1 σ1 hs1) (h2 : StepAt rules es p2 r2 σ2 hs2)
    {x1 x2 : Bytes}
    (hp1 : (r1.prems σ1 (freshVec p1.length r1.nFresh))[0]? = some (.linear (.user (Fact.State_ x1))))
    (hp2 : (r2.prems σ2 (freshVec p2.length r2.nFresh))[0]? = some (.linear (.user (Fact.State_ x2)))) :
    p1.length = p2.length ∧ r1 = r2 := by
  obtain ⟨u1, -, hu1, hl1⟩ := step_prem h1 0 hp1
  obtain ⟨u2, -, hu2, hl2⟩ := step_prem h2 0 hp2
  obtain ⟨pI1, σI1, hsI1, hI1, rfl, -⟩ := origin_State_ hes hu1
  obtain ⟨pI2, σI2, hsI2, hI2, rfl, -⟩ := origin_State_ hes hu2
  have e := hss _ _ ⟨step_act trace_disjoint hI1 1 rfl, step_act trace_disjoint hI2 1 rfl⟩
  rw [show pI1.length + Init.nFresh + 1 + 0 = pI2.length + Init.nFresh + 1 + 0 by omega] at hl1
  exact same_step_consume rule_names_nodup hl h1 h2 (hl1 rfl) (hl2 rfl)

/-- Two of the events `A`, `B`, `C` at `t1` and `t2`: they are logged by the same rule. -/
theorem same_rule {tr : ExecTrace} (hr : tr.Reachable transition) (hlin : Linear Action tr)
    (hres : Restrictions tr) {a1 a2 : Action} (ha1 : a1 = .A ∨ a1 = .B ∨ a1 = .C)
    (ha2 : a2 = .A ∨ a2 = .B ∨ a2 = .C) {t1 t2 : Nat}
    (h1 : ActionAt tr t1 (LAction.user a1)) (h2 : ActionAt tr t2 (LAction.user a2)) : a1 = a2 := by
  obtain ⟨hss, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p1, r1, σ1, hs1, hst1, rfl, hac1⟩ := act_step trace_disjoint hes h1
  obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hac2⟩ := act_step trace_disjoint hes h2
  rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with rfl | rfl | rfl <;> try rfl
  all_goals
    rule_cases mem_rules hst1.mem at hac1
    all_goals
      rule_cases mem_rules hst2.mem at hac2
      all_goals
        have := congrArg Rule.name (state_once hes hl hss hst1 hst2 rfl rfl).2
        simp at this

theorem A_excludesBC_proof : A_excludesBC := by
  intro tr hr hlin hres ⟨t, ht⟩
  exact ⟨fun ⟨_, h⟩ => (by cases same_rule hr hlin hres (by simp) (by simp) ht h),
    fun ⟨_, h⟩ => (by cases same_rule hr hlin hres (by simp) (by simp) ht h)⟩

theorem B_excludesAC_proof : B_excludesAC := by
  intro tr hr hlin hres ⟨t, ht⟩
  exact ⟨fun ⟨_, h⟩ => (by cases same_rule hr hlin hres (by simp) (by simp) ht h),
    fun ⟨_, h⟩ => (by cases same_rule hr hlin hres (by simp) (by simp) ht h)⟩

theorem C_excludesAC_proof : C_excludesAC := by
  intro tr hr hlin hres ⟨t, ht⟩
  exact ⟨fun ⟨_, h⟩ => (by cases same_rule hr hlin hres (by simp) (by simp) ht h),
    fun ⟨_, h⟩ => (by cases same_rule hr hlin hres (by simp) (by simp) ht h)⟩

theorem oneEventAlways_proof : oneEventAlways := by
  intro tr hr _ hres
  obtain ⟨-, hp, ⟨t, ht⟩, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pI, rI, σI, hsI, hI, rfl, haI⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hI.mem at haI
  rcases hp _ _ (step_act trace_disjoint hI 0 rfl) with ⟨t1, ht1⟩ | ⟨t1, ht1⟩ | ⟨t1, ht1⟩ <;>
    obtain ⟨pE, rE, σE, hsE, hE, rfl, haE⟩ := act_step trace_disjoint hes ht1 <;>
    rule_cases mem_rules hE.mem at haE
  · exact .inl (.inl ⟨_, step_act trace_disjoint hE 1 rfl⟩)
  · exact .inl (.inr ⟨_, step_act trace_disjoint hE 1 rfl⟩)
  · exact .inr ⟨_, step_act trace_disjoint hE 1 rfl⟩

end nestedNDC
