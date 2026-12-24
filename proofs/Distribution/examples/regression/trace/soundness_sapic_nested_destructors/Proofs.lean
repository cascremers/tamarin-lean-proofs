/-
  Design document §14 items 31 and 34, §16 (D70): the all-traces lemmas of
  `examples/regression/trace/soundness-sapic-nested-destructors.spthy` that Tamarin verifies, on
  Tamarin's translation of its processes, without hypotheses.

  Each process evaluates one nested destructor term in a `let`. Tamarin's translation evaluates
  `d(t)` in steps: a step stores `Let_…(t)`, and two rules consume it, one per equation of `d`
  (`Let_…(c1(x))` and `Let_…(c2(x))`, each storing `Let_…(x)`), while a third, the `else` step,
  logs an action whose restriction says that neither equation applies. The lemmas follow a process
  back from its event through the facts its steps consumed (`#sapic_origin_kit`):
  * a `then` branch whose term does not reduce (`Success(…)`) needs a stored `Let_…(c1(x))` or
    `Let_…(c2(x))` that only ever holds `'bad'` (or `c2('b')` where `c1(x)` is needed, …);
  * an `else` branch of a term that reduces (`UnexpectedFailure()`) logs a restriction action
    whose restriction fails for the term that was stored;
  * the results (`Result(…)`, `ScopeResult(…)`) are the stored terms, read back step by step.
  `c1`, `c2` and `pair` have no equation at their root, so they build nodes (`app_c1`, …), which
  are injective and differ from public names (`pub_ne_node`).
-/
import Distribution.examples.regression.trace.soundness_sapic_nested_destructors.Theory
import Distribution.Shared.SAPIC.TraceLemmas
import Distribution.Shared.SAPIC.FeatureTests

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR

namespace SoundnessSapicNestedDestructors

#tamarin_disjointness

open Lean in
/-- The syntax `stx` with every node at the position of `ref`. -/
private partial def atRef (ref : Syntax) : Syntax → Syntax
  | .node _ k args => .node (SourceInfo.fromRef ref) k (args.map (atRef ref))
  | .atom _ v => .atom (SourceInfo.fromRef ref) v
  | .ident _ raw n pre => .ident (SourceInfo.fromRef ref) raw n pre
  | .missing => .missing

open Lean Elab Command in
/-- `#sapicd_origin_only origin_F …`: the origin lemmas `origin_F` of the theory's origin kit (D82)
    named here, and the kit's lemmas that they use (now `#tamarin_origin_kit origin_F …`, D216).
    The theory has 178 rules: the whole kit (with the premise and conclusion lemmas of every rule) is
    not needed here. -/
elab "#sapicd_origin_only" ns:(ppSpace ident)* : command => do
  elabCommand (← `(command| #tamarin_origin_kit $ns*))

-- The origin lemmas of the facts that the proofs below follow back.
#sapicd_origin_only origin_State_111111111111
#sapicd_origin_only origin_Let_1111111111102
#sapicd_origin_only origin_Let_1111111111101
#sapicd_origin_only origin_Let_111111111111
#sapicd_origin_only origin_State_111111111211
#sapicd_origin_only origin_Let_1111111112103
#sapicd_origin_only origin_Let_1111111112102
#sapicd_origin_only origin_Let_1111111112101
#sapicd_origin_only origin_Let_111111111211
#sapicd_origin_only origin_State_11111111211
#sapicd_origin_only origin_Let_111111112104
#sapicd_origin_only origin_Let_111111112103
#sapicd_origin_only origin_Let_111111112102
#sapicd_origin_only origin_Let_111111112101
#sapicd_origin_only origin_Let_11111111211
#sapicd_origin_only origin_State_1111111211
#sapicd_origin_only origin_Let_11111112104
#sapicd_origin_only origin_Let_11111112103
#sapicd_origin_only origin_Let_11111112102
#sapicd_origin_only origin_State_111211
#sapicd_origin_only origin_Let_1112101
#sapicd_origin_only origin_Let_111211
#sapicd_origin_only origin_State_1211
#sapicd_origin_only origin_Let_12101
#sapicd_origin_only origin_Let_1211
#sapicd_origin_only origin_State_111111212
#sapicd_origin_only origin_State_11111212
#sapicd_origin_only origin_State_1111212
#sapicd_origin_only origin_Let_11112101
#sapicd_origin_only origin_Let_1111211
#sapicd_origin_only origin_State_11212
#sapicd_origin_only origin_Let_112101
#sapicd_origin_only origin_Let_11211
#sapicd_origin_only origin_State_2112
#sapicd_origin_only origin_State_111111211
#sapicd_origin_only origin_Let_1111112104
#sapicd_origin_only origin_Let_1111112103
#sapicd_origin_only origin_Let_1111112102
#sapicd_origin_only origin_Let_1111112101
#sapicd_origin_only origin_Let_111111211
#sapicd_origin_only origin_State_11111211
#sapicd_origin_only origin_Let_111112107
#sapicd_origin_only origin_Let_111112106
#sapicd_origin_only origin_Let_111112105
#sapicd_origin_only origin_Let_111112104
#sapicd_origin_only origin_Let_111112103
#sapicd_origin_only origin_Let_111112102
#sapicd_origin_only origin_Let_111112101
#sapicd_origin_only origin_Let_11111211
#sapicd_origin_only origin_State_1111211
#sapicd_origin_only origin_State_2111
#sapicd_origin_only origin_Let_21102
#sapicd_origin_only origin_Let_21101
#sapicd_origin_only origin_Let_2111

theorem pub_ne_node {s f : String} {args : List Bytes} : pub s ≠ node f args := fun h => by
  have := view_none_of_pub bytes_disjoint (isPub_pub s)
  rw [h, node_view] at this
  cases this

/-- `c1`, `c2` and `pair` have no equation at their root: they build nodes. -/
theorem app_c1 (args : List Bytes) : app sig "c1" args = node "c1" args :=
  TamarinDyLean.app_of_freeSym sig (by decide) args
theorem app_c2 (args : List Bytes) : app sig "c2" args = node "c2" args :=
  TamarinDyLean.app_of_freeSym sig (by decide) args
theorem app_pair (args : List Bytes) : app sig "pair" args = node "pair" args :=
  TamarinDyLean.app_of_freeSym sig (by decide) args

attribute [local simp] Init p_0_ p_0_1 p_0_11 p_0_111 p_0_1111 p_0_11111 p_0_111111 p_0_1111111 p_0_11111111 p_0_111111111 Unused_0_1111111111 letxdbadtag_0_11111111111 letxdbadtag_1_11111111111 letxdbadtag_2_11111111111 letxdbadtag_3_11111111111 letxdbadtag_4_11111111111 letxdbadtag_5_11111111111 letxdbadtag_6_11111111111 letxdbadtag_7_11111111111 eventSuccessunused_0_111111111111 p_0_1111111111111 eventFailureunused_0_111111111112 p_0_1111111111121 NestedFailure_0_1111111112 letxdcdbad_0_11111111121 letxdcdbad_1_11111111121 letxdcdbad_2_11111111121 letxdcdbad_3_11111111121 letxdcdbad_4_11111111121 letxdcdbad_5_11111111121 letxdcdbad_6_11111111121 letxdcdbad_7_11111111121 letxdcdbad_8_11111111121 letxdcdbad_9_11111111121 letxdcdbad_10_11111111121 eventSuccessnested_0_111111111211 p_0_1111111112111 eventFailurenested_0_111111111212 p_0_1111111112121 LeftFailure_0_111111112 letxdbaddcb_0_1111111121 letxdbaddcb_1_1111111121 letxdbaddcb_2_1111111121 letxdbaddcb_3_1111111121 letxdbaddcb_4_1111111121 letxdbaddcb_5_1111111121 letxdbaddcb_6_1111111121 letxdbaddcb_7_1111111121 letxdbaddcb_8_1111111121 letxdbaddcb_9_1111111121 letxdbaddcb_10_1111111121 letxdbaddcb_11_1111111121 letxdbaddcb_12_1111111121 eventSuccessleft_0_11111111211 p_0_111111112111 eventFailureleft_0_11111111212 p_0_111111112121 RightFailure_0_11111112 letxdcadbad_0_111111121 letxdcadbad_1_111111121 letxdcadbad_2_111111121 letxdcadbad_3_111111121 letxdcadbad_4_111111121 letxdcadbad_5_111111121 letxdcadbad_6_111111121 letxdcadbad_7_111111121 letxdcadbad_8_111111121 letxdcadbad_9_111111121 letxdcadbad_10_111111121 letxdcadbad_11_111111121 letxdcadbad_12_111111121 eventSuccessright_0_1111111211 p_0_11111112111 eventFailureright_0_1111111212 p_0_11111112121 Siblings_0_1111112 letxdcadcb_0_11111121 letxdcadcb_1_11111121 letxdcadcb_2_11111121 letxdcadcb_3_11111121 letxdcadcb_4_11111121 letxdcadcb_5_11111121 letxdcadcb_6_11111121 letxdcadcb_7_11111121 letxdcadcb_8_11111121 letxdcadcb_9_11111121 letxdcadcb_10_11111121 letxdcadcb_11_11111121 letxdcadcb_12_11111121 eventResultsiblingsx_0_111111211 p_0_1111112111 eventUnexpectedFailure_0_111111212 p_0_1111112121 NestedSuccess_0_111112 letxdcdcdcdcgood_0_1111121 letxdcdcdcdcgood_1_1111121 letxdcdcdcdcgood_2_1111121 letxdcdcdcdcgood_3_1111121 letxdcdcdcdcgood_4_1111121 letxdcdcdcdcgood_5_1111121 letxdcdcdcdcgood_6_1111121 letxdcdcdcdcgood_7_1111121 letxdcdcdcdcgood_8_1111121 letxdcdcdcdcgood_9_1111121 letxdcdcdcdcgood_10_1111121 letxdcdcdcdcgood_11_1111121 letxdcdcdcdcgood_12_1111121 letxdcdcdcdcgood_13_1111121 letxdcdcdcdcgood_14_1111121 letxdcdcdcdcgood_15_1111121 letxdcdcdcdcgood_16_1111121 letxdcdcdcdcgood_17_1111121 letxdcdcdcdcgood_18_1111121 letxdcdcdcdcgood_19_1111121 letxdcdcdcdcgood_20_1111121 eventResultnestedx_0_11111211 p_0_111112111 eventUnexpectedFailure_0_11111212 p_0_111112121 PatternSuccess_0_11112 lettagxdctaggood_0_111121 lettagxdctaggood_1_111121 lettagxdctaggood_2_111121 lettagxdctaggood_3_111121 lettagxdctaggood_4_111121 lettagxdctaggood_5_111121 eventResultpatternx_0_1111211 p_0_11112111 eventUnexpectedFailure_0_1111212 p_0_11112121 PatternFailure_0_1112 lettagxdcothergood_0_11121 lettagxdcothergood_1_11121 lettagxdcothergood_2_11121 lettagxdcothergood_3_11121 lettagxdcothergood_4_11121 lettagxdcothergood_5_11121 eventSuccesspattern_0_111211 p_0_1112111 eventFailurepattern_0_111212 p_0_1112121 MatchedSuccess_0_112 lettaggooddctaggood_0_1121 lettaggooddctaggood_1_1121 lettaggooddctaggood_2_1121 lettaggooddctaggood_3_1121 lettaggooddctaggood_4_1121 lettaggooddctaggood_5_1121 eventResultmatchedtaggood_0_11211 p_0_112111 eventUnexpectedFailure_0_11212 p_0_112121 MatchedFailure_0_12 lettaggooddcothergood_0_121 lettaggooddcothergood_1_121 lettaggooddcothergood_2_121 lettaggooddcothergood_3_121 lettaggooddcothergood_4_121 lettaggooddcothergood_5_121 eventSuccessmatched_0_1211 p_0_12111 eventFailurematched_0_1212 p_0_12121 Scope_0_2 newdestructor_0_21 lettagxtagdcdestructor_0_211 lettagxtagdcdestructor_1_211 lettagxtagdcdestructor_2_211 lettagxtagdcdestructor_3_211 lettagxtagdcdestructor_4_211 lettagxtagdcdestructor_5_211 lettagxtagdcdestructor_6_211 lettagxtagdcdestructor_7_211 eventScopeResultdestructorx_0_2111 p_0_21111 eventUnexpectedFailure_0_2112 p_0_21121

/-- `c1`, `c2` and pairs are injective, and differ from each other and from public names. -/
theorem c1_inj {a b : Bytes} (h : app sig "c1" [a] = app sig "c1" [b]) : a = b := by
  rw [app_c1, app_c1] at h; simpa using (node_inj h).2
theorem c2_inj {a b : Bytes} (h : app sig "c2" [a] = app sig "c2" [b]) : a = b := by
  rw [app_c2, app_c2] at h; simpa using (node_inj h).2
theorem pair_inj {a b c d : Bytes} (h : tuple sig [a, b] = tuple sig [c, d]) : a = c ∧ b = d := by
  simp only [tuple, app_pair] at h; simpa using (node_inj h).2
theorem c1_ne_c2 {a b : Bytes} : app sig "c1" [a] ≠ app sig "c2" [b] := fun h => by
  rw [app_c1, app_c2] at h; exact absurd (node_inj h).1 (by decide)
theorem pub_ne_c1 {s : String} {a : Bytes} : pub s ≠ app sig "c1" [a] := fun h => by
  rw [app_c1] at h; exact pub_ne_node h
theorem pub_ne_c2 {s : String} {a : Bytes} : pub s ≠ app sig "c2" [a] := fun h => by
  rw [app_c2] at h; exact pub_ne_node h
theorem pub_ne_pair {s : String} {a b : Bytes} : pub s ≠ tuple sig [a, b] := fun h => by
  simp only [tuple, app_pair] at h; exact pub_ne_node h
theorem pair_ne_pub_fst {s t : String} {a b : Bytes} (h : s ≠ t) : tuple sig [pub s, a] ≠ tuple sig [pub t, b] :=
  fun e => h (pub_eq_pub.1 (pair_inj e).1)

set_option hygiene false in
/-- `e` equates terms that differ: a public name and `c1(…)`, `c2(…)` or a pair, or `c1(…)` and
    `c2(…)`. -/
local macro "absurd_eq " e:term:max : tactic => `(tactic| (
  first
  | exact (pub_ne_c1 $e).elim | exact (pub_ne_c1 ($e).symm).elim
  | exact (pub_ne_c2 $e).elim | exact (pub_ne_c2 ($e).symm).elim
  | exact (pub_ne_pair $e).elim | exact (pub_ne_pair ($e).symm).elim
  | exact (c1_ne_c2 $e).elim | exact (c1_ne_c2 ($e).symm).elim
  | exact (pair_ne_pub_fst (by decide) $e).elim))

set_option hygiene false in
/-- A step `h` that consumed (premise 0) a `Let_…(c1(x))` or `Let_…(c2(x))` that, by its origin
    `o`, holds a different term. -/
local macro "dead_let " h:ident o:ident : tactic => `(tactic| (
  obtain ⟨u', -, hu', -⟩ := prem0_linear $h rfl
  obtain ⟨_, _, _, _, -, e'⟩ := $o hes hu'
  first | absurd_eq e' | absurd_eq e'.1))

/-- `Result('matched', x)` is logged only by the step of the `then` branch of `MatchedSuccess`,
    with `x = <'tag', 'good'>`. -/
theorem matched_result_proof : matched_result := by
  intro tr h _ _ x i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  all_goals try (simp [pub_eq_pub] at hm; done)
  simpa using hm

/-- `ScopeResult(s, x)`: `x` is the `destructor.40` of the step of `d(c2(s))`, which consumed
    `Let_2111(c2(x), s)`, stored as `Let_2111(c2(s), s)`. -/
theorem scope_preserved_proof : scope_preserved := by
  intro tr h _ _ s x i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  simp only [eventScopeResultdestructorx_0_2111, List.mem_singleton, Action.ScopeResult.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, h1, -, e1a, e1b⟩ := origin_State_2111 hes hu
  obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
  obtain ⟨p2, σ2, hs2, h2, -, e2a, e2b, e2c⟩ := origin_Let_21102 hes hu1
  obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
  rcases origin_Let_21101 hes hu2 with ⟨p3, σ3, hs3, h3, -, e3a, e3b⟩ | ⟨p3, σ3, hs3, h3, -, e3a, e3b⟩
  · dead_let h3 origin_Let_2111
  · obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
    obtain ⟨p4, σ4, hs4, h4, -, e4a, e4b⟩ := origin_Let_2111 hes hu3
    have e4 := c2_inj e4a
    have e2 := (pair_inj e2a).2
    rw [← e1a, ← e1b, ← e2, ← e2b, ← e3a, ← e3b, ← e4, e4b]

theorem no_unexpected_failure_proof : no_unexpected_failure := by
  intro tr h _ hr i hi
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  · -- `Siblings`: every `else` step logs an action whose restriction fails
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    rcases origin_State_111111212 hes hu with ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩
    · exact r24 _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r26 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r28 _ (Tamarin.SapicF.step_act trace_disjoint h1 1 rfl) _ rfl
    · exact r29 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r30 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
  · -- `NestedSuccess`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    rcases origin_State_11111212 hes hu with ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩
    · exact r32 _ (Tamarin.SapicF.step_act trace_disjoint h1 1 rfl) _ rfl
    · exact r33 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r34 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r36 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r38 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 1 rfl) _ rfl
    · exact r39 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r40 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r42 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
  · -- `PatternSuccess`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    rcases origin_State_1111212 hes hu with ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩
    · exact r44 _ (Tamarin.SapicF.step_act trace_disjoint h1 1 rfl) _ rfl
    · obtain ⟨u2, -, hu2, -⟩ := prem0_linear h1 rfl
      rcases origin_Let_11112101 hes hu2 with ⟨p2, σ2, hs2, h2, -, e2⟩ | ⟨p2, σ2, hs2, h2, -, e2⟩
      · dead_let h2 origin_Let_1111211
      · obtain ⟨u3, -, hu3, -⟩ := prem0_linear h2 rfl
        obtain ⟨p3, σ3, hs3, h3, -, e3⟩ := origin_Let_1111211 hes hu3
        exact r45 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ ((c2_inj e3).trans e2)
  · -- `MatchedSuccess`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    rcases origin_State_11212 hes hu with ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩
    · exact r49 _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · obtain ⟨u2, -, hu2, -⟩ := prem0_linear h1 rfl
      rcases origin_Let_112101 hes hu2 with ⟨p2, σ2, hs2, h2, -, e2⟩ | ⟨p2, σ2, hs2, h2, -, e2⟩
      · obtain ⟨u3, -, hu3, -⟩ := prem0_linear h2 rfl
        obtain ⟨p3, σ3, hs3, h3, -, e3⟩ := origin_Let_11211 hes hu3
        exact r51 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) ((c1_inj e3).trans e2)
      · dead_let h2 origin_Let_11211
  · -- `Scope`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    rcases origin_State_2112 hes hu with ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩ | ⟨p1, σ1, hs1, h1, -⟩
    · exact r56 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 1 rfl) _ rfl
    · exact r57 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl
    · exact r58 _ _ (Tamarin.SapicF.step_act trace_disjoint h1 0 rfl) _ rfl

theorem no_failed_success_proof : no_failed_success := by
  intro tr h _ _ l i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  · -- `Unused`: `d('bad')` does not reduce
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_111111111111 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -⟩ := origin_Let_1111111111102 hes hu1
    obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    rcases origin_Let_1111111111101 hes hu2 with ⟨p3, σ3, hs3, h3, -⟩ | ⟨p3, σ3, hs3, h3, -⟩
    · dead_let h3 origin_Let_111111111111
    · dead_let h3 origin_Let_111111111111
  · -- `NestedFailure`: the inner `d('bad')` does not reduce
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_111111111211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    rcases origin_Let_1111111112103 hes hu1 with ⟨p2, σ2, hs2, h2, -⟩ | ⟨p2, σ2, hs2, h2, -⟩
    all_goals
      obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
      obtain ⟨p3, σ3, hs3, h3, -⟩ := origin_Let_1111111112102 hes hu2
      obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
      rcases origin_Let_1111111112101 hes hu3 with ⟨p4, σ4, hs4, h4, -⟩ | ⟨p4, σ4, hs4, h4, -⟩
      · dead_let h4 origin_Let_111111111211
      · dead_let h4 origin_Let_111111111211
  · -- `LeftFailure`: `d('bad')` does not reduce
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_11111111211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -⟩ := origin_Let_111111112104 hes hu1
    obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    rcases origin_Let_111111112103 hes hu2 with ⟨p3, σ3, hs3, h3, -⟩ | ⟨p3, σ3, hs3, h3, -⟩
    all_goals
      obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
      obtain ⟨p4, σ4, hs4, h4, -⟩ := origin_Let_111111112102 hes hu3
      obtain ⟨u4, -, hu4, -⟩ := prem0_linear h4 rfl
      rcases origin_Let_111111112101 hes hu4 with ⟨p5, σ5, hs5, h5, -⟩ | ⟨p5, σ5, hs5, h5, -⟩
      · dead_let h5 origin_Let_11111111211
      · dead_let h5 origin_Let_11111111211
  · -- `RightFailure`: `d('bad')` does not reduce
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_1111111211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    obtain ⟨p2, σ2, hs2, h2, -⟩ := origin_Let_11111112104 hes hu1
    obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    rcases origin_Let_11111112103 hes hu2 with ⟨p3, σ3, hs3, h3, -⟩ | ⟨p3, σ3, hs3, h3, -⟩
    · dead_let h3 origin_Let_11111112102
    · dead_let h3 origin_Let_11111112102
  · -- `PatternFailure`: `<'other', 'good'>` is no `<'tag', x>`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_111211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    rcases origin_Let_1112101 hes hu1 with ⟨p2, σ2, hs2, h2, -, e2⟩ | ⟨p2, σ2, hs2, h2, -, e2⟩
    · obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
      obtain ⟨p3, σ3, hs3, h3, -, e3⟩ := origin_Let_111211 hes hu2
      absurd_eq ((c1_inj e3).trans e2)
    · dead_let h2 origin_Let_111211
  · -- `MatchedFailure`: `<'other', 'good'>` is no `<'tag', 'good'>`
    obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
    obtain ⟨p1, σ1, hs1, h1, -⟩ := origin_State_1211 hes hu
    obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
    rcases origin_Let_12101 hes hu1 with ⟨p2, σ2, hs2, h2, -, e2⟩ | ⟨p2, σ2, hs2, h2, -, e2⟩
    · dead_let h2 origin_Let_1211
    · obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
      obtain ⟨p3, σ3, hs3, h3, -, e3⟩ := origin_Let_1211 hes hu2
      absurd_eq ((c2_inj e3).trans e2)

/-- `Result('pattern', x)`: `<'tag', x>` is the term of `d(c2(<'tag', 'good'>))`. -/
theorem pattern_result_proof : pattern_result := by
  intro tr h _ _ x i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  all_goals try (simp [pub_eq_pub] at hm; done)
  replace hm : x = σ.«x.7» := by simpa using hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_1111211 hes hu
  obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
  rcases origin_Let_11112101 hes hu1 with ⟨p2, σ2, hs2, h2, -, e2⟩ | ⟨p2, σ2, hs2, h2, -, e2⟩
  · dead_let h2 origin_Let_1111211
  · obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
    obtain ⟨p3, σ3, hs3, h3, -, e3⟩ := origin_Let_1111211 hes hu2
    have e := (pair_inj ((c2_inj e3).trans e2)).2
    rw [hm, ← e1, ← e]

/-- `Result('siblings', x)`: `x = <d(c1('a')), d(c2('b'))>`, each component read back from the
    step of its equation. -/
theorem siblings_result_proof : siblings_result := by
  intro tr h _ _ x i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  all_goals try (simp [pub_eq_pub] at hm; done)
  replace hm : x = σ.«x.5» := by simpa using hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_111111211 hes hu
  obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
  obtain ⟨p2, σ2, hs2, h2, -, e2, -, -⟩ := origin_Let_1111112104 hes hu1
  obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
  rcases origin_Let_1111112103 hes hu2 with ⟨p3, σ3, hs3, h3, -, e3a, e3b⟩ | ⟨p3, σ3, hs3, h3, -, e3a, e3b⟩
  · dead_let h3 origin_Let_1111112102
  · obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
    obtain ⟨p4, σ4, hs4, h4, -, e4a, e4b⟩ := origin_Let_1111112102 hes hu3
    obtain ⟨u4, -, hu4, -⟩ := prem0_linear h4 rfl
    rcases origin_Let_1111112101 hes hu4 with ⟨p5, σ5, hs5, h5, -, e5⟩ | ⟨p5, σ5, hs5, h5, -, e5⟩
    · obtain ⟨u5, -, hu5, -⟩ := prem0_linear h5 rfl
      obtain ⟨p6, σ6, hs6, h6, -, e6⟩ := origin_Let_111111211 hes hu5
      rw [hm, ← e1, ← e2, ← e3a, ← e3b, ← e4b, ← e5, ← c1_inj e6, ← c2_inj e4a]
    · dead_let h5 origin_Let_111111211

/-- `Result('nested', x)`: `x` is read back through the four steps of
    `d(c1(d(c2(d(c1(d(c2('good'))))))))`, innermost last. -/
theorem nested_result_proof : nested_result := by
  intro tr h _ _ x i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  rule_cases mem_rules hst.mem at hm
  all_goals try (simp [pub_eq_pub] at hm; done)
  replace hm : x = σ.«x.6» := by simpa using hm
  obtain ⟨u, -, hu, -⟩ := prem0_linear hst rfl
  obtain ⟨p1, σ1, hs1, h1, -, e1⟩ := origin_State_11111211 hes hu
  obtain ⟨u1, -, hu1, -⟩ := prem0_linear h1 rfl
  -- `d(c1(d31))`
  rcases origin_Let_111112107 hes hu1 with ⟨p2, σ2, hs2, h2, -, e2⟩ | ⟨p2, σ2, hs2, h2, -, e2⟩
  rotate_left
  · dead_let h2 origin_Let_111112106
  obtain ⟨u2, -, hu2, -⟩ := prem0_linear h2 rfl
  obtain ⟨p3, σ3, hs3, h3, -, e3a, -⟩ := origin_Let_111112106 hes hu2
  obtain ⟨u3, -, hu3, -⟩ := prem0_linear h3 rfl
  -- `d(c2(d30))`
  rcases origin_Let_111112105 hes hu3 with ⟨p4, σ4, hs4, h4, -, e4⟩ | ⟨p4, σ4, hs4, h4, -, e4⟩
  · dead_let h4 origin_Let_111112104
  obtain ⟨u4, -, hu4, -⟩ := prem0_linear h4 rfl
  obtain ⟨p5, σ5, hs5, h5, -, e5a, -⟩ := origin_Let_111112104 hes hu4
  obtain ⟨u5, -, hu5, -⟩ := prem0_linear h5 rfl
  -- `d(c1(d29))`
  rcases origin_Let_111112103 hes hu5 with ⟨p6, σ6, hs6, h6, -, e6⟩ | ⟨p6, σ6, hs6, h6, -, e6⟩
  rotate_left
  · dead_let h6 origin_Let_111112102
  obtain ⟨u6, -, hu6, -⟩ := prem0_linear h6 rfl
  obtain ⟨p7, σ7, hs7, h7, -, e7a, -⟩ := origin_Let_111112102 hes hu6
  obtain ⟨u7, -, hu7, -⟩ := prem0_linear h7 rfl
  -- `d(c2('good'))`
  rcases origin_Let_111112101 hes hu7 with ⟨p8, σ8, hs8, h8, -, e8⟩ | ⟨p8, σ8, hs8, h8, -, e8⟩
  · dead_let h8 origin_Let_11111211
  obtain ⟨u8, -, hu8, -⟩ := prem0_linear h8 rfl
  obtain ⟨p9, σ9, hs9, h9, -, e9⟩ := origin_Let_11111211 hes hu8
  rw [hm, ← e1, ← e2, ← c1_inj e3a, ← e4, ← c2_inj e5a, ← e6, ← c1_inj e7a, ← e8, ← c2_inj e9]

end SoundnessSapicNestedDestructors
