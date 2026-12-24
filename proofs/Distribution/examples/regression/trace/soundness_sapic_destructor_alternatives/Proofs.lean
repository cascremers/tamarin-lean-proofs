/-
  Design document §14 items 31 and 34, §16 (D70): `no_failure1`, `no_failure2` and
  `no_invalid_success` of `examples/regression/trace/soundness-sapic-destructor-alternatives.spthy`,
  on Tamarin's translation of the processes `new s; let x = d(c1(s)) in …`,
  `new s; let y = d(c2(s)) in …` and `let z = d('invalid') in …`, where the destructor `d` has
  two equations `d(c1(x)) = x` and `d(c2(x)) = x`, without hypotheses.

  * `Failure1()` (`Failure2()`) consumes `State_11112(s)` (`State_12112(s)`). The two rules that
    store it are the `else` steps of the `let`, and each logs an action whose restriction it
    violates: the step that finds no equation logs `Restr_…_3_…_1(c1(s))` (`Restr_…_3_…_2(c2(s))`),
    whose restriction says that `c1(s)` is no `c1(x)`; the step after an equation logs
    `Restr_…_5_…_1(x)`, which says that `x` is no variable.
  * `InvalidSuccess(z)` consumes `State_211(z)`, stored from `Let_2101(z)`, which the two equation
    steps store from `Let_211(c1(x))` or `Let_211(c2(x))`. The only rule that stores `Let_211`
    stores `Let_211('invalid')`, and a public name is no application of `c1` or `c2`.
-/
import Distribution.examples.regression.trace.soundness_sapic_destructor_alternatives.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicDestructorAlternatives

#tamarin_disjointness

#sapic_origin_kit

attribute [local simp] Init p_0_ p_0_1 P_0_11 news_0_111 letxdcs_0_1111 letxdcs_1_1111 letxdcs_2_1111 letxdcs_3_1111 letxdcs_4_1111 letxdcs_5_1111 eventSuccessx_0_11111 p_0_111111 eventFailure_0_11112 p_0_111121 P_0_12 news_0_121 letydcs_0_1211 letydcs_1_1211 letydcs_2_1211 letydcs_3_1211 letydcs_4_1211 letydcs_5_1211 eventSuccessy_0_12111 p_0_121111 eventFailure_0_12112 p_0_121121 PI_0_2 letzdinvalid_0_21 letzdinvalid_1_21 letzdinvalid_2_21 letzdinvalid_3_21 letzdinvalid_4_21 letzdinvalid_5_21 eventInvalidSuccessz_0_211 p_0_2111 eventInvalidFailure_0_212 p_0_2121 

/-- A public name is no node. -/
theorem pub_ne_node {s f : String} {as : List Bytes} : (pub s = node f as) ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

/-- An action of the step `h` (its first or second) is logged at its event. -/
local macro "restr_act " h:ident : term => `(act_of_step trace_disjoint $h (by
  first
    | exact List.mem_cons_self ..
    | exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- `c1` and `c2` are at the root of no equation: they build nodes. -/
theorem c1_node (args : List Bytes) : app sig "c1" args = node "c1" args := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem c2_node (args : List Bytes) : app sig "c2" args = node "c2" args := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem no_failure1_proof : no_failure1 := by
  intro tr h _ hr i hi
  obtain ⟨rx31, -, rx51, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_11112 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
  · exact rx31 _ _ (restr_act h') _ rfl
  · exact rx51 _ _ (restr_act h') _ rfl

theorem no_failure2_proof : no_failure2 := by
  intro tr h _ hr i hi
  obtain ⟨-, -, -, -, ry32, ry51, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_12112 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
  · exact ry32 _ _ (restr_act h') _ rfl
  · exact ry51 _ _ (restr_act h') _ rfl

theorem no_invalid_success_proof : no_invalid_success := by
  intro tr h _ hr z i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_211 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h1 rfl
  rcases origin_Let_2101 hes hv with ⟨p2, σ2, hs2, h2, -⟩ | ⟨p2, σ2, hs2, h2, -⟩
  all_goals
    obtain ⟨w, -, hw, -⟩ := prem0_linear h2 rfl
    obtain ⟨q, τ, ks, hq, -, e⟩ := origin_Let_211 hes hw
    simp only [c1_node, c2_node] at e
    exact pub_ne_node.1 e

end SoundnessSapicDestructorAlternatives
