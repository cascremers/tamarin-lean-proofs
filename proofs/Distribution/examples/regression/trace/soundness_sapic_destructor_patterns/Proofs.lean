/-
  Design document §14 items 31 and 34, §16 (D70): twelve all-traces lemmas of
  `examples/regression/trace/soundness-sapic-destructor-patterns.spthy`, on Tamarin's translation
  of its processes, without hypotheses.

  Each process `X()` runs `let <'tag', x> = d(…) in event Result('X', x) else event Failure('X')`
  (or with `overlap(…)`). Tamarin's translation stores the destructor's argument in `Let_…1(…)`
  (step `_0_`); the steps `_1_` and `_2_` apply the destructor's equations by matching that
  argument and store the result in `Let_…01(x.12)`; `_4_` matches the result against the
  pattern `<'tag', x>`. The `else` cases `_3_` (no equation applies) and `_5_` (the result does not
  match the pattern) log actions whose restrictions say so.

  * `…_no_result`: `Result('X', x)` follows `_4_`, which consumed `Let_…01(<'tag', x>)`; for
    `Constant`, `Auxiliary` and `Output` no equation matches the stored argument, so no `Let_…01`
    is stored (`let01_X`); for `Pattern` the result is `<'wrong', 'ok'>`, no `<'tag', x>`; for
    `Absent` and `Nested` no rule logs `Result`.
  * `…_no_failure`: `Failure('X')` follows `_3_` or `_5_`, and each violates its restriction: the
    equation does apply, and the result `<'tag', 'ok'>` (or `<'tag', x.10>`) matches.
  * `correct_results`: every result is `'ok'` (`res_X`).
  * `bound_no_success`: `WrongBound()` needs the result `<'tag', 'other'>` to be `<'tag', x.11>`
    for the fresh `x.11` of `new x.11`.

  Values: `c`, `alt`, `guard` and `pair` are at the root of no equation, so they build nodes
  (`c_node`, …) and equations between such values reduce to equations between their components
  (`pnorm`).
-/
import Distribution.examples.regression.trace.soundness_sapic_destructor_patterns.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace SoundnessSapicDestructorPatterns

#tamarin_disjointness

/-- `c`, `alt`, `guard` and `pair` are at the root of no equation: they build nodes. -/
theorem c_node (args : List Bytes) : app sig "c" args = node "c" args := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem alt_node (args : List Bytes) : app sig "alt" args = node "alt" args := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem guard_node (args : List Bytes) : app sig "guard" args = node "guard" args := TamarinDyLean.app_of_freeSym sig (by decide) _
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

#sapic_origin_kit

attribute [local simp] Init p_0_ p_0_1 p_0_11 p_0_111 p_0_1111 p_0_11111 p_0_111111 p_0_1111111 p_0_11111111 p_0_111111111 First_0_1111111111 lettagxbitstringdctagokguardaatagok_0_11111111111 lettagxbitstringdctagokguardaatagok_1_11111111111 lettagxbitstringdctagokguardaatagok_2_11111111111 lettagxbitstringdctagokguardaatagok_3_11111111111 lettagxbitstringdctagokguardaatagok_4_11111111111 lettagxbitstringdctagokguardaatagok_5_11111111111 eventResultFirstxbitstring_0_111111111111 p_0_1111111111111 eventFailureFirst_0_111111111112 p_0_1111111111121 Second_0_1111111112 lettagxbitstringdalttagokguardaatagok_0_11111111121 lettagxbitstringdalttagokguardaatagok_1_11111111121 lettagxbitstringdalttagokguardaatagok_2_11111111121 lettagxbitstringdalttagokguardaatagok_3_11111111121 lettagxbitstringdalttagokguardaatagok_4_11111111121 lettagxbitstringdalttagokguardaatagok_5_11111111121 eventResultSecondxbitstring_0_111111111211 p_0_1111111112111 eventFailureSecond_0_111111111212 p_0_1111111112121 Constant_0_111111112 lettagxbitstringdctagokwrongaatagok_0_1111111121 lettagxbitstringdctagokwrongaatagok_1_1111111121 lettagxbitstringdctagokwrongaatagok_2_1111111121 lettagxbitstringdctagokwrongaatagok_3_1111111121 lettagxbitstringdctagokwrongaatagok_4_1111111121 lettagxbitstringdctagokwrongaatagok_5_1111111121 eventResultConstantxbitstring_0_11111111211 p_0_111111112111 eventFailureConstant_0_11111111212 p_0_111111112121 Auxiliary_0_11111112 lettagxbitstringdctagokguardabtagok_0_111111121 lettagxbitstringdctagokguardabtagok_1_111111121 lettagxbitstringdctagokguardabtagok_2_111111121 lettagxbitstringdctagokguardabtagok_3_111111121 lettagxbitstringdctagokguardabtagok_4_111111121 lettagxbitstringdctagokguardabtagok_5_111111121 eventResultAuxiliaryxbitstring_0_1111111211 p_0_11111112111 eventFailureAuxiliary_0_1111111212 p_0_11111112121 Output_0_1111112 lettagxbitstringdctagokguardaatagother_0_11111121 lettagxbitstringdctagokguardaatagother_1_11111121 lettagxbitstringdctagokguardaatagother_2_11111121 lettagxbitstringdctagokguardaatagother_3_11111121 lettagxbitstringdctagokguardaatagother_4_11111121 lettagxbitstringdctagokguardaatagother_5_11111121 eventResultOutputxbitstring_0_111111211 p_0_1111112111 eventFailureOutput_0_111111212 p_0_1111112121 Pattern_0_111112 lettagxbitstringdcwrongokguardaawrongok_0_1111121 lettagxbitstringdcwrongokguardaawrongok_1_1111121 lettagxbitstringdcwrongokguardaawrongok_2_1111121 lettagxbitstringdcwrongokguardaawrongok_3_1111121 lettagxbitstringdcwrongokguardaawrongok_4_1111121 lettagxbitstringdcwrongokguardaawrongok_5_1111121 eventResultPatternxbitstring_0_11111211 p_0_111112111 eventFailurePattern_0_11111212 p_0_111112121 Overlap_0_11112 lettagxbitstringoverlapctagokguard_0_111121 lettagxbitstringoverlapctagokguard_1_111121 lettagxbitstringoverlapctagokguard_2_111121 lettagxbitstringoverlapctagokguard_3_111121 lettagxbitstringoverlapctagokguard_4_111121 lettagxbitstringoverlapctagokguard_5_111121 eventResultOverlapxbitstring_0_1111211 p_0_11112111 eventFailureOverlap_0_1111212 p_0_11112121 Absent_0_1112 eventFailureAbsent_0_11121 p_0_111211 Nested_0_112 eventFailureNested_0_1121 p_0_11211 Bound_0_12 newx_0_121 lettagxoverlapctagxguard_0_1211 lettagxoverlapctagxguard_1_1211 lettagxoverlapctagxguard_2_1211 lettagxoverlapctagxguard_3_1211 lettagxoverlapctagxguard_4_1211 lettagxoverlapctagxguard_5_1211 eventBoundx_0_12111 p_0_121111 eventFailureBound_0_12112 p_0_121121 BoundFail_0_2 newx_0_21 lettagxoverlapctagotherguard_0_211 lettagxoverlapctagotherguard_1_211 lettagxoverlapctagotherguard_2_211 lettagxoverlapctagotherguard_3_211 lettagxoverlapctagotherguard_4_211 lettagxoverlapctagotherguard_5_211 eventWrongBound_0_2111 p_0_21111 eventFailureBoundFail_0_2112 p_0_21121

set_option hygiene false in
/-- Reduce an equation between values built from `c`, `alt`, `guard`, pairs and public names to
    equations between their components (or close the goal if they differ). -/
local macro "pnorm" " at " h:ident : tactic => `(tactic|
  simp [tuple, c_node, alt_node, guard_node, pair_node', node_eq_iff, pub_ne_node, node_ne_pub,
    pub_eq_pub] at $h:ident)

attribute [local simp] pub_eq_pub

set_option hygiene false in
/-- The two cases of `let01_…`: the stored value is the result of the equation (`e'.1`), or two
    of the destructor's arguments differ where the equation needs equal ones (`a` and `b`, or
    `<'tag', 'ok'>` and `<'tag', 'other'>`). -/
local macro "let01_close" : tactic => `(tactic| first
  | (simp only [tuple, pair_node']; exact e'.1.symm)
  | (simp only [tuple, pair_node']; exact e'.symm)
  | exact absurd (e'.2.1.1.trans e'.2.1.2.symm) (by simp)
  | exact absurd (e'.1.trans e'.2.2.symm) (by simp [node_eq_iff]))

/-- A stored `Let_1111111111101(a)` (the result of the destructor of `First()`): a is ⟪pub "tag", pub "ok"⟫. -/
theorem let01_First {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_1111111111101 a)))) : a = ⟪pub "tag", pub "ok"⟫ := by
  rcases origin_Let_1111111111101 hes hu with ⟨q, τ, ks, hq, -, e⟩ | ⟨q, τ, ks, hq, -, e⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨-, -, -, -, -, e'⟩ := origin_Let_111111111111 hes hv
    rw [← e]
    pnorm at e'
  all_goals let01_close

/-- A stored `Let_1111111112101(a)` (the result of the destructor of `Second()`): a is ⟪pub "tag", pub "ok"⟫. -/
theorem let01_Second {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_1111111112101 a)))) : a = ⟪pub "tag", pub "ok"⟫ := by
  rcases origin_Let_1111111112101 hes hu with ⟨q, τ, ks, hq, -, e⟩ | ⟨q, τ, ks, hq, -, e⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨-, -, -, -, -, e'⟩ := origin_Let_111111111211 hes hv
    rw [← e]
    pnorm at e'
  all_goals let01_close

/-- A stored `Let_111111112101(a)` (the result of the destructor of `Constant()`): there is none. -/
theorem let01_Constant {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_111111112101 a)))) : False := by
  rcases origin_Let_111111112101 hes hu with ⟨q, τ, ks, hq, -, e⟩ | ⟨q, τ, ks, hq, -, e⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨-, -, -, -, -, e'⟩ := origin_Let_11111111211 hes hv
    pnorm at e'
  all_goals let01_close

/-- A stored `Let_11111112101(a)` (the result of the destructor of `Auxiliary()`): there is none. -/
theorem let01_Auxiliary {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_11111112101 a)))) : False := by
  rcases origin_Let_11111112101 hes hu with ⟨q, τ, ks, hq, -, e⟩ | ⟨q, τ, ks, hq, -, e⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨-, -, -, -, -, e'⟩ := origin_Let_1111111211 hes hv
    pnorm at e'
  all_goals let01_close

/-- A stored `Let_1111112101(a)` (the result of the destructor of `Output()`): there is none. -/
theorem let01_Output {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_1111112101 a)))) : False := by
  rcases origin_Let_1111112101 hes hu with ⟨q, τ, ks, hq, -, e⟩ | ⟨q, τ, ks, hq, -, e⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨-, -, -, -, -, e'⟩ := origin_Let_111111211 hes hv
    pnorm at e'
  all_goals let01_close

/-- A stored `Let_111112101(a)` (the result of the destructor of `Pattern()`): a is ⟪pub "wrong", pub "ok"⟫. -/
theorem let01_Pattern {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_111112101 a)))) : a = ⟪pub "wrong", pub "ok"⟫ := by
  rcases origin_Let_111112101 hes hu with ⟨q, τ, ks, hq, -, e⟩ | ⟨q, τ, ks, hq, -, e⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨-, -, -, -, -, e'⟩ := origin_Let_11111211 hes hv
    rw [← e]
    pnorm at e'
  all_goals let01_close

/-- A stored `Let_11112101(a)` (the result of the destructor of `Overlap()`): a is ⟪pub "tag", pub "ok"⟫. -/
theorem let01_Overlap {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_11112101 a)))) : a = ⟪pub "tag", pub "ok"⟫ := by
  rcases origin_Let_11112101 hes hu with ⟨q, τ, ks, hq, -, e⟩ | ⟨q, τ, ks, hq, -, e⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨-, -, -, -, -, e'⟩ := origin_Let_1111211 hes hv
    rw [← e]
    pnorm at e'
  all_goals let01_close


/-- A stored `Let_121101(a, b)` (the result of `overlap(c(<'tag', x.10>), guard)` in `Bound()`, with
    the `new x.10` as `b`): `a = <'tag', b>`. -/
theorem let01_Bound {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a b : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_121101 a b)))) : a = ⟪pub "tag", b⟫ := by
  rcases origin_Let_121101 hes hu with ⟨q, τ, ks, hq, -, e, eb⟩ | ⟨q, τ, ks, hq, -, e, eb⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨p0, σ0, hs0, h0, -, e', eb'⟩ := origin_Let_12111 hes hv
    rw [← e, ← eb, ← eb']
    pnorm at e'
  · simp only [tuple, pair_node']; exact e'.1.symm
  · simp only [tuple, pair_node']; exact e'.symm

/-- A stored `Let_21101(a, b)` (the result of `overlap(c(<'tag', 'other'>), guard)` in
    `BoundFail()`, with the `new x.11` as `b`): `a = <'tag', 'other'>`, and `b` is a fresh value. -/
theorem let01_BoundFail {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {a b : Bytes}
    (hu : es[u]? = some (.st (.user (.Let_21101 a b)))) : a = ⟪pub "tag", pub "other"⟫ ∧ isFresh b = true := by
  rcases origin_Let_21101 hes hu with ⟨q, τ, ks, hq, -, e, eb⟩ | ⟨q, τ, ks, hq, -, e, eb⟩
  all_goals
    obtain ⟨v, -, hv, -⟩ := prem0_linear hq rfl
    obtain ⟨p0, σ0, hs0, h0, -, e', eb'⟩ := origin_Let_2111 hes hv
    obtain ⟨w, -, hw, -⟩ := prem0_linear h0 rfl
    obtain ⟨pf, σf, hsf, hf, -, ef⟩ := origin_State_211 hes hw
    rw [← e, ← eb, ← eb', ← ef]
    pnorm at e'
    refine ⟨?_, ?_⟩
  · simp only [tuple, pair_node']; exact e'.1.symm
  · simp only [newx_0_21.«x.11», freshVec_get _ newx_0_21.nFresh 0 (by decide)]; exact isFresh_freshValue _
  · simp only [tuple, pair_node']; exact e'.symm
  · simp only [newx_0_21.«x.11», freshVec_get _ newx_0_21.nFresh 0 (by decide)]; exact isFresh_freshValue _

/-! ### The state facts of the events -/

/-- `State_111111111111(x)` (before `Result('First', x)`) is stored after the `let`'s step `_4_`,
    which consumed `Let_1111111111101(<'tag', x>)`: `x = 'ok'`. -/
theorem res_First {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {x : Bytes}
    (hu : es[u]? = some (.st (.user (.State_111111111111 x)))) : x = pub "ok" := by
  obtain ⟨p, σ, hs, h4, -, ex⟩ := origin_State_111111111111 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h4 rfl
  have := let01_First hes hv
  simp only [tuple, pair_node', node_eq_iff, List.cons.injEq] at this
  rw [← ex]; exact this.2.2.1

theorem res_Second {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {x : Bytes}
    (hu : es[u]? = some (.st (.user (.State_111111111211 x)))) : x = pub "ok" := by
  obtain ⟨p, σ, hs, h4, -, ex⟩ := origin_State_111111111211 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h4 rfl
  have := let01_Second hes hv
  simp only [tuple, pair_node', node_eq_iff, List.cons.injEq] at this
  rw [← ex]; exact this.2.2.1

theorem res_Overlap {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {x : Bytes}
    (hu : es[u]? = some (.st (.user (.State_1111211 x)))) : x = pub "ok" := by
  obtain ⟨p, σ, hs, h4, -, ex⟩ := origin_State_1111211 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h4 rfl
  have := let01_Overlap hes hv
  simp only [tuple, pair_node', node_eq_iff, List.cons.injEq] at this
  rw [← ex]; exact this.2.2.1

/-- `State_11111111211(x)` (before `Result('Constant', x)`) is never stored. -/
theorem res_Constant {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {x : Bytes}
    (hu : es[u]? = some (.st (.user (.State_11111111211 x)))) : False := by
  obtain ⟨p, σ, hs, h4, -, -⟩ := origin_State_11111111211 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h4 rfl
  exact let01_Constant hes hv

theorem res_Auxiliary {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {x : Bytes}
    (hu : es[u]? = some (.st (.user (.State_1111111211 x)))) : False := by
  obtain ⟨p, σ, hs, h4, -, -⟩ := origin_State_1111111211 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h4 rfl
  exact let01_Auxiliary hes hv

theorem res_Output {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {x : Bytes}
    (hu : es[u]? = some (.st (.user (.State_111111211 x)))) : False := by
  obtain ⟨p, σ, hs, h4, -, -⟩ := origin_State_111111211 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h4 rfl
  exact let01_Output hes hv

/-- `State_11111211(x)` (before `Result('Pattern', x)`) needs `Let_111112101(<'tag', x>)`, but the
    destructor's result is `<'wrong', 'ok'>`. -/
theorem res_Pattern {es : List (Entry Fact Action)} (hes : ReachableE rules es) {u : Nat} {x : Bytes}
    (hu : es[u]? = some (.st (.user (.State_11111211 x)))) : False := by
  obtain ⟨p, σ, hs, h4, -, -⟩ := origin_State_11111211 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h4 rfl
  have := let01_Pattern hes hv
  simp [tuple, pair_node', node_eq_iff] at this


/-! ### The lemmas -/

set_option hygiene false in
/-- The step `hst` of the event `hi` on `build es` (for a reachable trace `tr`), with the case split
    over its rule; the cases whose actions do not include the event's are closed. -/
local macro "event_step" : tactic => `(tactic| (
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm))

/-- No rule logs `Result('Absent', x)`. -/
theorem absent_no_result_proof : absent_no_result := by
  intro tr h _ _ x i hi
  event_step

/-- No rule logs `Result('Nested', x)`. -/
theorem nested_no_result_proof : nested_no_result := by
  intro tr h _ _ x i hi
  event_step

theorem constant_no_result_proof : constant_no_result := by
  intro tr h _ _ x i hi
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  exact res_Constant hes hu

theorem auxiliary_no_result_proof : auxiliary_no_result := by
  intro tr h _ _ x i hi
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  exact res_Auxiliary hes hu

theorem output_no_result_proof : output_no_result := by
  intro tr h _ _ x i hi
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  exact res_Output hes hu

theorem pattern_no_result_proof : pattern_no_result := by
  intro tr h _ _ x i hi
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  exact res_Pattern hes hu


/-- `Failure('First')` follows a step that stored `State_111111111112()`: the `else` of the `let`
    at the destructor (`_3_`, whose restriction `_2` says that the argument matches no equation
    `d(c(x), <guard, y, y>, x)`, false for `x = <'tag', 'ok'>`, `y = 'a'`), or at the pattern
    (`_5_`, whose restriction says that the destructor's result is no `<'tag', x.1>`; it is
    `<'tag', 'ok'>`). -/
theorem first_no_failure_proof : first_no_failure := by
  intro tr h _ hr i hi
  obtain ⟨-, r2, r3, -⟩ := hr
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_111111111112 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
  · exact r2 _ (act_of_step trace_disjoint h' (by simp)) _ _ rfl
  · obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
    exact r3 σ'.«destructor.14» _ (act_of_step trace_disjoint h' (by simp)) (pub "ok") (let01_First hes hv).symm

theorem second_no_failure_proof : second_no_failure := by
  intro tr h _ hr i hi
  obtain ⟨-, -, -, r1, -, r3, -⟩ := hr
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_111111111212 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
  · exact r1 _ (act_of_step trace_disjoint h' (by simp)) _ _ rfl
  · obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
    exact r3 σ'.«destructor.15» _ (act_of_step trace_disjoint h' (by simp)) (pub "ok") (let01_Second hes hv).symm

theorem overlap_no_failure_proof : overlap_no_failure := by
  intro tr h _ hr i hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r1, -, r3, -⟩ := hr
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_1111212 hes hu with ⟨p', σ', hs', h', -⟩ | ⟨p', σ', hs', h', -⟩
  · exact r1 _ (act_of_step trace_disjoint h' (by simp)) _ _ rfl
  · obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
    exact r3 σ'.«destructor.20» _ (act_of_step trace_disjoint h' (by simp)) (pub "ok") (let01_Overlap hes hv).symm

/-- `Failure('Bound')` follows `State_12112(x.10)`: from `_3_`, whose action
    `Restr_…_3_1211_1(<c(<'tag', x.10>), guard>)` violates its restriction, or from `_5_`, whose
    restriction says that the destructor's result is no `<'tag', x.10>`; it is. -/
theorem bound_no_failure_proof : bound_no_failure := by
  intro tr h _ hr i hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, r1, -, r3, -⟩ := hr
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  rcases origin_State_12112 hes hu with ⟨p', σ', hs', h', -, -⟩ | ⟨p', σ', hs', h', -, -⟩
  · have ha := act_of_step trace_disjoint h' (a := Action.Restr_lettagxoverlapctagxguard_3_1211_1
      ⟪c(⟪pub "tag", σ'.«x.10»⟫), guard()⟫) (by simp)
    exact r1 _ _ ha _ _ rfl
  · obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
    have ha := act_of_step trace_disjoint h' (a := Action.Restr_lettagxoverlapctagxguard_5_1211_1
      ⟪pub "tag", σ'.«x.10»⟫ σ'.«destructor.22») (by simp)
    exact r3 _ _ _ ha (let01_Bound hes hv).symm

/-- `WrongBound()` follows `State_2111(x.11)`, stored by `_4_` from `Let_21101(<'tag', x.11>, x.11)`:
    the destructor's result `<'tag', 'other'>` would be `<'tag', x.11>` for the fresh `x.11`. -/
theorem bound_no_success_proof : bound_no_success := by
  intro tr h _ _ i hi
  event_step
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p', σ', hs', h', -, -⟩ := origin_State_2111 hes hu
  obtain ⟨v, -, hv, -⟩ := prem0_linear h' rfl
  obtain ⟨e, hf⟩ := let01_BoundFail hes hv
  simp only [tuple, pair_node', node_eq_iff, List.cons.injEq, true_and, and_true] at e
  rw [e] at hf
  simp [isFresh, pub, bytes_disjoint.rnd_lit] at hf

/-- `Result(label, x)` is logged by the event of one of the seven processes with a result; in
    `First()`, `Second()` and `Overlap()` the value is `'ok'`, and in the others there is none. -/
theorem correct_results_proof : correct_results := by
  intro tr h _ _ label x i hi
  event_step
  all_goals
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    simp at hm
    rw [hm.2]
  · exact res_First hes hu
  · exact res_Second hes hu
  · exact (res_Constant hes hu).elim
  · exact (res_Auxiliary hes hu).elim
  · exact (res_Output hes hu).elim
  · exact (res_Pattern hes hu).elim
  · exact res_Overlap hes hu

end SoundnessSapicDestructorPatterns
