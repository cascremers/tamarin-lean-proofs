/-
  Design document §14 items 31 and 34, §16 (D70): `no_success` of
  `examples/regression/trace/soundness-sapic-nested-destructor-failure-chain.spthy`, on Tamarin's
  translation of its process, a chain of eight `let <'tag', x> = <'tag', d('bad')> in event
  Success() else …`, without hypotheses.

  `d` is a destructor with the one equation `d(c(x)) = x`, so `d('bad')` does not reduce and every
  `let` takes its `else` branch. Each `Success()` is logged by the step of a `then` branch, which
  consumed `State_…(x)`; following the state facts back (`#sapic_origin_kit`), that state was
  stored by the step that consumed `Let_…02(<'tag', x>, d)`, stored by the step that consumed
  `Let_…01(d)`, stored by the step that consumed `Let_…1(c(d))`, the step of the equation. But the
  only `Let_…1` ever stored is `Let_…1('bad')`, and the public name `'bad'` is no `c(…)`
  (`pub_ne_node`).
-/
import Distribution.examples.regression.trace.soundness_sapic_nested_destructor_failure_chain.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicNestedDestructorFailureChain

#tamarin_disjointness

#sapic_origin_kit

/-- A public name is no node `f(…)`. -/
theorem pub_ne_node {s f : String} {args : List Bytes} : pub s ≠ node f args := fun h => by
  have := view_none_of_pub bytes_disjoint (isPub_pub s)
  rw [h, node_view] at this
  cases this

attribute [local simp] Init lettagxtagdbad_0_ lettagxtagdbad_1_ lettagxtagdbad_2_ lettagxtagdbad_3_ lettagxtagdbad_4_ lettagxtagdbad_5_ lettagxtagdbad_6_ eventSuccess_0_1 p_0_11 lettagxtagdbad_0_2 lettagxtagdbad_1_2 lettagxtagdbad_2_2 lettagxtagdbad_3_2 lettagxtagdbad_4_2 lettagxtagdbad_5_2 lettagxtagdbad_6_2 eventSuccess_0_21 p_0_211 lettagxtagdbad_0_22 lettagxtagdbad_1_22 lettagxtagdbad_2_22 lettagxtagdbad_3_22 lettagxtagdbad_4_22 lettagxtagdbad_5_22 lettagxtagdbad_6_22 eventSuccess_0_221 p_0_2211 lettagxtagdbad_0_222 lettagxtagdbad_1_222 lettagxtagdbad_2_222 lettagxtagdbad_3_222 lettagxtagdbad_4_222 lettagxtagdbad_5_222 lettagxtagdbad_6_222 eventSuccess_0_2221 p_0_22211 lettagxtagdbad_0_2222 lettagxtagdbad_1_2222 lettagxtagdbad_2_2222 lettagxtagdbad_3_2222 lettagxtagdbad_4_2222 lettagxtagdbad_5_2222 lettagxtagdbad_6_2222 eventSuccess_0_22221 p_0_222211 lettagxtagdbad_0_22222 lettagxtagdbad_1_22222 lettagxtagdbad_2_22222 lettagxtagdbad_3_22222 lettagxtagdbad_4_22222 lettagxtagdbad_5_22222 lettagxtagdbad_6_22222 eventSuccess_0_222221 p_0_2222211 lettagxtagdbad_0_222222 lettagxtagdbad_1_222222 lettagxtagdbad_2_222222 lettagxtagdbad_3_222222 lettagxtagdbad_4_222222 lettagxtagdbad_5_222222 lettagxtagdbad_6_222222 eventSuccess_0_2222221 p_0_22222211 lettagxtagdbad_0_2222222 lettagxtagdbad_1_2222222 lettagxtagdbad_2_2222222 lettagxtagdbad_3_2222222 lettagxtagdbad_4_2222222 lettagxtagdbad_5_2222222 lettagxtagdbad_6_2222222 eventSuccess_0_22222221 p_0_222222211 eventFinished_0_22222222 p_0_222222221

set_option hygiene false in
/-- The `then` branch of one of the eight `let`s: the step `h` of its `Success()` consumed
    `State_…(x)`, stored by the step that consumed `Let_…02(<'tag', x>, d)`, stored by the step that
    consumed `Let_…01(d)`, stored by the step that consumed `Let_…1(c(d))`; but only `Let_…1('bad')`
    is ever stored, and `'bad'` is no `c(…)`. -/
local macro "then_branch " h:ident oS:ident o2:ident o1:ident oL:ident : tactic => `(tactic| (
  obtain ⟨u, -, hu, -⟩ := prem0_linear $h rfl
  obtain ⟨p1, σ1, hs1, h1, -⟩ := $oS hes hu
  obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
  obtain ⟨p2, σ2, hs2, h2, -⟩ := $o2 hes hu1
  obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
  obtain ⟨p3, σ3, hs3, h3, -⟩ := $o1 hes hu2
  obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
  obtain ⟨p4, σ4, hs4, h4, -, e⟩ := $oL hes hu3
  exact pub_ne_node e))

theorem no_success_proof : no_success := by
  intro tr h _ _ i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  · then_branch hst origin_State_1 origin_Let_02 origin_Let_01 origin_Let_1
  · then_branch hst origin_State_21 origin_Let_202 origin_Let_201 origin_Let_21
  · then_branch hst origin_State_221 origin_Let_2202 origin_Let_2201 origin_Let_221
  · then_branch hst origin_State_2221 origin_Let_22202 origin_Let_22201 origin_Let_2221
  · then_branch hst origin_State_22221 origin_Let_222202 origin_Let_222201 origin_Let_22221
  · then_branch hst origin_State_222221 origin_Let_2222202 origin_Let_2222201 origin_Let_222221
  · then_branch hst origin_State_2222221 origin_Let_22222202 origin_Let_22222201 origin_Let_2222221
  · then_branch hst origin_State_22222221 origin_Let_222222202 origin_Let_222222201 origin_Let_22222221

end SoundnessSapicNestedDestructorFailureChain
