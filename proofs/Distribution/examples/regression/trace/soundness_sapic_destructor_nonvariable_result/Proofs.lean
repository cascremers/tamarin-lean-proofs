/-
  Design document §14 items 31 and 34, §16 (D70): `no_failure`, `no_wrong` and `success_okay` of
  `examples/regression/trace/soundness-sapic-destructor-nonvariable-result.spthy`, on Tamarin's
  translation of its processes, without hypotheses.

  The destructors `check` and `open` have equations whose right-hand side is no variable
  (`check(valid(x)) = okay`, `open(box(<x, y>)) = <x, y>`). Each `let` of the processes is
  translated into steps that store the destructor's argument in a `Let_…` fact, match it against
  the equations' left-hand sides and store the result, or take the `else` branch with an action
  whose restriction says that no equation (or pattern) applies.

  * `no_failure`: `Failure()` ends the `else` branch of four `let`s whose destructor terms all
    reduce. Every rule that stores the branch's state fact logs an action whose restriction it
    violates; for `open` and `snd` this needs the stored result, found by following the `Let_…`
    facts back to the stored argument (`box(<'k', valid(s.1)>)`).
  * `no_wrong`: `Wrong(y)` ends the `then` branch of `let y.3 = check(s.1)`, which needs the fresh
    `s.1` to be `boxed(x)` or `valid(x)` (`fresh_State_11112`), or of
    `let <'z', b.2> = open(box(<'k', s.1>))`, which needs `'k'` to be `'z'`.
  * `success_okay`: `Success(y)` follows `let y.1 = check(valid(s.1))`; its result is `okay`, since
    the stored `valid(s.1)` is no `boxed(x)`.
-/
import Distribution.examples.regression.trace.soundness_sapic_destructor_nonvariable_result.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace SoundnessSapicDestructorNonvariableResult

#tamarin_disjointness

#sapic_origin_kit

attribute [local simp] Init news_0_ p_0_1 p_0_11 p_0_111 p_0_1111 p_0_11111 letycheckvalids_0_111111 letycheckvalids_1_111111 letycheckvalids_2_111111 letycheckvalids_3_111111 letycheckvalids_4_111111 letycheckvalids_5_111111 eventSuccessy_0_1111111 p_0_11111111 eventFailure_0_1111112 p_0_11111121 letycheckboxeds_0_111112 letycheckboxeds_1_111112 letycheckboxeds_2_111112 letycheckboxeds_3_111112 letycheckboxeds_4_111112 letycheckboxeds_5_111112 eventUnboxedy_0_1111121 p_0_11111211 eventFailure_0_1111122 p_0_11111221 letychecks_0_11112 letychecks_1_11112 letychecks_2_11112 letychecks_3_11112 letychecks_4_11112 letychecks_5_11112 eventWrongy_0_111121 p_0_1111211 eventRejected_0_111122 p_0_1111221 letkbopenboxks_0_1112 letkbopenboxks_1_1112 letkbopenboxks_2_1112 letkbopenboxks_3_1112 letkbopenboxks_4_1112 eventOpenedb_0_11121 p_0_111211 eventFailure_0_11122 p_0_111221 letzbopenboxks_0_112 letzbopenboxks_1_112 letzbopenboxks_2_112 letzbopenboxks_3_112 letzbopenboxks_4_112 eventWrongb_0_1121 p_0_11211 eventPatternFailed_0_1122 p_0_11221 letychecksndopenboxkvalids_0_12 letychecksndopenboxkvalids_1_12 letychecksndopenboxkvalids_2_12 letychecksndopenboxkvalids_3_12 letychecksndopenboxkvalids_4_12 letychecksndopenboxkvalids_5_12 letychecksndopenboxkvalids_6_12 letychecksndopenboxkvalids_7_12 letychecksndopenboxkvalids_8_12 letychecksndopenboxkvalids_9_12 letychecksndopenboxkvalids_10_12 letychecksndopenboxkvalids_11_12 letychecksndopenboxkvalids_12_12 letychecksndopenboxkvalids_13_12 eventNestedy_0_121 p_0_1211 eventFailure_0_122 p_0_1221 

attribute [local simp] pub_eq_pub

/-- `box`, `boxed`, `valid` and `pair` are at the root of no equation: they build nodes. -/
theorem box_node (args : List Bytes) : app sig "box" args = node "box" args := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem boxed_node (args : List Bytes) : app sig "boxed" args = node "boxed" args := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem valid_node (args : List Bytes) : app sig "valid" args = node "valid" args := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem pair_node' (args : List Bytes) : app sig "pair" args = node "pair" args := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- Nodes are equal iff their symbols and arguments are. -/
theorem node_eq_iff {f g : String} {as bs : List Bytes} : node f as = node g bs ↔ f = g ∧ as = bs :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- A public name is no node. -/
theorem pub_ne_node {s f : String} {as : List Bytes} : (pub s = node f as) ↔ False := by
  refine ⟨fun h => ?_, False.elim⟩
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

theorem node_ne_pub {s f : String} {as : List Bytes} : (node f as = pub s) ↔ False :=
  ⟨fun h => pub_ne_node.1 h.symm, False.elim⟩

set_option hygiene false in
/-- Reduce an equation between values built from `box`, `boxed`, `valid`, pairs and public names
    to equations between their components (or close the goal if they differ). -/
local macro "pnorm" " at " h:ident : tactic => `(tactic|
  simp [tuple, box_node, boxed_node, valid_node, pair_node', node_eq_iff, pub_ne_node, node_ne_pub,
    pub_eq_pub] at $h:ident)

/-- The action of the step `h` (its first or second action) is logged at its event. -/
local macro "restr_act " h:ident : term => `(act_of_step trace_disjoint $h (by
  first
    | exact List.mem_cons_self ..
    | exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- The fresh value `s.1` of `new s.1`, as stored in `State_1(s.1)`, …, `State_11112(s.1)`. -/
theorem fresh_State_1 {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.State_1 a)))) : isFresh a = true := by
  obtain ⟨p, σ, hs, h, -, e⟩ := origin_State_1 hes hu
  rw [← e]
  simp only [news_0_.«s.1», freshVec_get _ news_0_.nFresh 0 (by decide)]
  exact isFresh_freshValue _

theorem fresh_State_11 {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.State_11 a)))) : isFresh a = true := by
  obtain ⟨p, σ, hs, h, -, e⟩ := origin_State_11 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h rfl
  exact e ▸ fresh_State_1 hes hv

theorem fresh_State_111 {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.State_111 a)))) : isFresh a = true := by
  obtain ⟨p, σ, hs, h, -, e⟩ := origin_State_111 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h rfl
  exact e ▸ fresh_State_11 hes hv

theorem fresh_State_1111 {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.State_1111 a)))) : isFresh a = true := by
  obtain ⟨p, σ, hs, h, -, e⟩ := origin_State_1111 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h rfl
  exact e ▸ fresh_State_111 hes hv

theorem fresh_State_11112 {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.State_11112 a)))) : isFresh a = true := by
  obtain ⟨p, σ, hs, h, -, e⟩ := origin_State_11112 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h rfl
  exact e ▸ fresh_State_1111 hes hv

theorem no_failure_proof : no_failure := by
  intro tr h _ hr i hi
  obtain ⟨-, rv2, rv5, rb1, -, rb5, -, -, -, rk2, rk4, -, -, rn2, rn4, rn6, rn8, -, rn11, rn13, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  all_goals obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  · -- `let y.1 = check(valid(s.1))`: the equation `check(valid(x)) = okay` applies
    rcases origin_State_1111112 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
    · exact rv2 _ _ (restr_act h') _ rfl
    · exact rv5 _ _ (restr_act h') _ rfl
  · -- `let y.2 = check(boxed(s.1))`: the equation `check(boxed(x)) = x` applies
    rcases origin_State_1111122 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
    · exact rb1 _ _ (restr_act h') _ rfl
    · exact rb5 _ _ (restr_act h') _ rfl
  · -- `let <'k', b.1> = open(box(<'k', s.1>))`: the result `<'k', s.1>` matches
    rcases origin_State_11122 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
    · exact rk2 _ _ (restr_act h') _ _ rfl
    · obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
      obtain ⟨q, τ, ks, hq, -, e1, -⟩ := origin_Let_111201 hes hv
      obtain ⟨w, -, hw, -⟩ := prem0_linear hq rfl
      obtain ⟨q2, τ2, ks2, hq2, -, e2, -⟩ := origin_Let_11121 hes hw
      pnorm at e2
      exact rk4 _ _ (restr_act h') τ.«y.5» (by rw [← e1, ← e2.1])
  · -- `let y.4 = check(snd(open(box(<'k', valid(s.1)>))))`: every step applies
    rcases origin_State_122 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩ |
      ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
    · exact rn2 _ _ (restr_act h') _ _ rfl
    · exact rn4 _ _ (restr_act h') _ rfl
    · -- the result of `open` is a pair
      obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
      obtain ⟨q, τ, ks, hq, -, e1, -, e1'⟩ := origin_Let_1202 hes hv
      obtain ⟨w, -, hw, -⟩ := prem0_linear hq rfl
      obtain ⟨q2, τ2, ks2, hq2, -, e2, -⟩ := origin_Let_1201 hes hw
      exact rn6 _ _ (restr_act h') _ _ (by rw [e2, e1'])
    · exact rn8 _ _ (restr_act h') _ rfl
    · -- the result of `snd` is `valid(s.1)`
      obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
      obtain ⟨q7, σ7, ks7, h7, -, e7, -, -⟩ := origin_Let_1204 hes hv
      obtain ⟨v7, -, hv7, -⟩ := prem0_linear h7 rfl
      obtain ⟨q5, σ5, ks5, h5, -, e5, -⟩ := origin_Let_1203 hes hv7
      obtain ⟨v5, -, hv5, -⟩ := prem0_linear h5 rfl
      obtain ⟨q3, σ3, ks3, h3, -, e3, -, -⟩ := origin_Let_1202 hes hv5
      obtain ⟨v3, -, hv3, -⟩ := prem0_linear h3 rfl
      obtain ⟨q1, σ1, ks1, h1, -, e1, -⟩ := origin_Let_1201 hes hv3
      obtain ⟨v1, -, hv1, -⟩ := prem0_linear h1 rfl
      obtain ⟨q0, σ0, ks0, h0, -, e0, -⟩ := origin_Let_121 hes hv1
      have e31 := e1.trans e3
      pnorm at e0
      pnorm at e31
      exact rn11 _ _ (restr_act h') σ0.«s.1» (by rw [← e7, ← e5, ← e31.2, ← e0.2]; simp [valid_node])
    · exact rn13 _ _ (restr_act h') _ rfl

theorem no_wrong_proof : no_wrong := by
  intro tr h _ _ y i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  all_goals obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  · -- `let y.3 = check(s.1)`: neither equation applies to the fresh `s.1`
    obtain ⟨p', σ', hs', h', -, -, -⟩ := origin_State_111121 hes hu
    obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
    rcases origin_Let_1111201 hes hv with ⟨q, τ, ks, hq, -, -, -⟩ | ⟨q, τ, ks, hq, -, -, -⟩
    all_goals
      obtain ⟨w, -, hw, -⟩ := prem0_linear hq rfl
      obtain ⟨q2, τ2, ks2, hq2, -, e2, -⟩ := origin_Let_111121 hes hw
      obtain ⟨w2, -, hw2, -⟩ := prem0_linear hq2 rfl
      have hf := fresh_State_11112 hes hw2
      rw [e2] at hf
      simp [isFresh, boxed_node, valid_node, bytes_disjoint.rnd_node] at hf
  · -- `let <'z', b.2> = open(box(<'k', s.1>))`: the result `<'k', s.1>` does not match
    obtain ⟨p', σ', hs', h', -, -, -⟩ := origin_State_1121 hes hu
    obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
    obtain ⟨q, τ, ks, hq, -, e1, -⟩ := origin_Let_11201 hes hv
    obtain ⟨w, -, hw, -⟩ := prem0_linear hq rfl
    obtain ⟨q2, τ2, ks2, hq2, -, e2, -⟩ := origin_Let_1121 hes hw
    pnorm at e1
    pnorm at e2
    rw [← e2.1] at e1
    simp at e1

theorem success_okay_proof : success_okay := by
  intro tr h _ _ y i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p', σ', hs', h', -, -, e⟩ := origin_State_1111111 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
  rcases origin_Let_11111101 hes hv with ⟨q, τ, ks, hq, -, e1, -⟩ | ⟨q, τ, ks, hq, -, e1, -⟩
  · -- `check(boxed(x)) = x` would need the stored `valid(s.1)` to be `boxed(x)`
    obtain ⟨w, -, hw, -⟩ := prem0_linear hq rfl
    obtain ⟨q2, τ2, ks2, hq2, -, e2, -⟩ := origin_Let_1111111 hes hw
    pnorm at e2
  · -- `check(valid(x)) = okay`
    simp only [eventSuccessy_0_1111111, List.mem_singleton, Action.Success.injEq] at hm
    rw [hm, ← e, ← e1]

end SoundnessSapicDestructorNonvariableResult
