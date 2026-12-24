/-
  Design document §14 items 31 and 34, §16 (D70): `no_wrong` of
  `examples/regression/trace/sapic-destructor-nullary.spthy`, on Tamarin's translation of the
  processes `let y = d in …`, `let y = c(d) in …` and `let 'a' = d in …` with the nullary
  destructor `d` (equation `d = ok`), without hypotheses.

  `Wrong()` is logged at three places:
  * after `State_1112()` and `State_1122()`, the `else` branches of `let y = d` and
    `let y = c(d)`: every rule that stores these state facts logs an action whose restriction it
    violates (`'unit' = 'unit' ⇒ ⊥`, or `y = x ⇒ ⊥` for `y := x`);
  * after `State_21()`, the `then` branch of `let 'a' = d`: its step consumes `Let_201('a')`, but
    the only rule that stores `Let_201` stores `Let_201(ok)`, and the public name `'a'` is no
    application of the function `ok`.
-/
import Distribution.examples.regression.trace.sapic_destructor_nullary.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SapicDestructorNullary

#tamarin_disjointness

#sapic_origin_kit

attribute [local simp] Init p_0_ p_0_1 p_0_11 letyd_0_111 letyd_1_111 letyd_2_111 letyd_3_111 letyd_4_111 eventSeeny_0_1111 p_0_11111 eventWrong_0_1112 p_0_11121 letycd_0_112 letycd_1_112 letycd_2_112 letycd_3_112 letycd_4_112 letycd_5_112 letycd_6_112 eventNestedy_0_1121 p_0_11211 eventWrong_0_1122 p_0_11221 eventMissing_0_12 p_0_121 letad_0_2 letad_1_2 letad_2_2 letad_3_2 letad_4_2 eventWrong_0_21 p_0_211 eventMismatch_0_22 p_0_221

/-- A public name is no node. -/
theorem pub_ne_node {s f : String} {as : List Bytes} : (pub s = node f as) ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

/-- The action of the step `h` (its first action) is logged at its event. -/
local macro "restr_act " h:ident : term => `(act_of_step trace_disjoint $h (by
  first
    | exact List.mem_cons_self ..
    | exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- `ok` is at the root of no equation: it builds a node. -/
theorem ok_node (args : List Bytes) : app sig "ok" args = node "ok" args := TamarinDyLean.app_of_freeSym sig (by decide) _

theorem no_wrong_proof : no_wrong := by
  intro tr h _ hr i hi
  obtain ⟨ry2, ry4, rc2, rc4, rc6, -, -, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  all_goals obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  · -- `let y = d`, `else` branch: the equation `d = ok` applies
    rcases origin_State_1112 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
    · exact ry2 _ (restr_act h') rfl
    · exact ry4 _ _ (restr_act h') _ rfl
  · -- `let y = c(d)`, `else` branch
    rcases origin_State_1122 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩ |
      ⟨p', σ', hs', h', -⟩
    · exact rc2 _ (restr_act h') rfl
    · exact rc4 _ _ (restr_act h') _ rfl
    · exact rc6 _ _ (restr_act h') _ rfl
  · -- `let 'a' = d`, `then` branch: `Let_201('a')` is never stored, only `Let_201(ok)`
    obtain ⟨p', σ', hs', h', -, e⟩ := origin_State_21 hes hu
    obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
    obtain ⟨q, τ, ks, hq, -, e'⟩ := origin_Let_201 hes hv
    rw [ok_node] at e'
    exact pub_ne_node.1 e'.symm

end SapicDestructorNullary
