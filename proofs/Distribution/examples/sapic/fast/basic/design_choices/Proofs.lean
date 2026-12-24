/-
  Design document §14 item 31 (D99): `visit_once` of `examples/sapic/fast/basic/design-choices.spthy`,
  on Tamarin's translation of the process
  `!(lock 's'; lookup 'visited' as v in unlock 's' else event Visit(); insert 'visited', 's'; unlock 's')`.

  A `Visit` is logged by `eventVisit_0_112`, after the failed lookup `lookupvisitedasv_1_11`
  (`IsNotSet('visited')`) and the lock `locks_0_1` (`Lock_0('0', l, 's')`, with a fresh `l`) of its
  session, along the state facts. Of two visits with different locks, say the first lock at `c1`
  before the second at `c2`, the restriction `locking_0` gives an `Unlock_0('0', l1, 's')` between
  them. It is not the unlock after a successful lookup (`unlocks_0_111`): that lookup would consume
  the `State_11(l1)` of the first session, which its failed lookup consumed (linearity; `State_11`
  is unique by its fresh lock). So it is the unlock after `insertvisiteds_0_1121`, whose
  `Insert('visited', 's')` comes before `c2`, and so before the second session's
  `IsNotSet('visited')`, against `set_notin`. With the same lock step, both visits go back to the
  same `State_11` and are one step.
-/
import Distribution.examples.sapic.fast.basic.design_choices.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace DesignChoices

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init p_0_ p_1_ locks_0_1 lookupvisitedasv_0_11 lookupvisitedasv_1_11 unlocks_0_111 p_0_1111 eventVisit_0_112 insertvisiteds_0_1121 unlocks_0_11211 p_0_112111

/-- **The lock of an earlier session is released by an insert**: if the session of lock step `L1`
    reached the failed lookup `N1`, and a later session locked at `L2` and reached its failed lookup
    `N2`, then `set_notin` is violated. -/
theorem no_two {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
    (hnotin : set_notin (build es)) (hlock : locking_0 (build es))
    {pL1 pL2 pN1 pN2 : List (Entry Fact Action)} {σL1 σL2 : locks_0_1.Vars}
    {σN1 σN2 : lookupvisitedasv_1_11.Vars} {hsL1 hsL2 hsN1 hsN2 : List Nat}
    (hL1 : StepAt rules es pL1 locks_0_1 σL1 hsL1) (hL2 : StepAt rules es pL2 locks_0_1 σL2 hsL2)
    (hN1 : StepAt rules es pN1 lookupvisitedasv_1_11 σN1 hsN1)
    (hN2 : StepAt rules es pN2 lookupvisitedasv_1_11 σN2 hsN2)
    (hw1 : pL1.length + locks_0_1.nFresh + 1 + 0 ∈ (lookupvisitedasv_1_11.instAt σN1 hsN1 pN1.length).linear)
    (hc2 : pL2.length + locks_0_1.nFresh < pN2.length) (hlt : pL1.length < pL2.length) : False := by
  have e0 : locks_0_1.nFresh = 1 := rfl
  rcases hlock _ _ _ _ _ _ _ ⟨step_act trace_disjoint hL1 0 rfl, step_act trace_disjoint hL2 1 rfl⟩ with
    (⟨-, m, ⟨⟨⟨⟨hm, hm1⟩, hm2⟩, -⟩, -⟩, -⟩ | h) | h
  rotate_left
  · omega
  · omega
  obtain ⟨pU, rU, σU, hsU, hU, rfl, haU⟩ := act_step trace_disjoint hes hm
  rule_cases mem_rules hU.mem at haU
  · -- `unlocks_0_111`: its lookup consumed the first session's `State_11(l1)`
    simp only [unlocks_0_111, List.mem_cons, Action.Unlock_0.injEq, reduceCtorEq, List.not_mem_nil,
      or_false] at haU
    obtain ⟨x, -, hx, -⟩ := step_prem hU 0 rfl
    obtain ⟨pQ, σQ, hsQ, hQ, rfl, hQl, -⟩ := origin_State_111 hes hx
    obtain ⟨y, -, hy, hyl⟩ := step_prem hQ 0 rfl
    have hw := hL1.conc 0 (by simp)
    simp only [locks_0_1, List.getElem_cons_zero] at hw
    rw [hQl, ← haU.2.1] at hy
    have := same_State_11_0 hes hl hy hw
    subst this
    have := congrArg Rule.name (same_step_consume rule_names_nodup hl hQ hN1 (hyl rfl) hw1).2
    simp at this
  · -- `unlocks_0_11211`: after the insert of the first session
    obtain ⟨x, hx1, hx, -⟩ := step_prem hU 0 rfl
    obtain ⟨pI, σI, hsI, hI, rfl, -⟩ := origin_State_11211 hes hx
    have := hnotin _ _ (step_act trace_disjoint hN2 0 rfl) _ _ (step_act trace_disjoint hI 0 rfl)
    simp at hx1 this hm2 hc2
    omega

/-- The session behind a `Visit` step: its lock step and its failed lookup. -/
theorem visit_chain {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    {pV : List (Entry Fact Action)} {σV : eventVisit_0_112.Vars} {hsV : List Nat}
    (hV : StepAt rules es pV eventVisit_0_112 σV hsV) :
    ∃ (pN : List (Entry Fact Action)) (σN : lookupvisitedasv_1_11.Vars) (hsN : List Nat)
      (pL : List (Entry Fact Action)) (σL : locks_0_1.Vars) (hsL : List Nat),
      StepAt rules es pN lookupvisitedasv_1_11 σN hsN ∧ StepAt rules es pL locks_0_1 σL hsL ∧
      pN.length + lookupvisitedasv_1_11.nFresh + 1 + 0 ∈ (eventVisit_0_112.instAt σV hsV pV.length).linear ∧
      pL.length + locks_0_1.nFresh + 1 + 0 ∈ (lookupvisitedasv_1_11.instAt σN hsN pN.length).linear ∧
      pL.length + locks_0_1.nFresh < pN.length := by
  obtain ⟨u, -, hu, hul⟩ := step_prem hV 0 rfl
  obtain ⟨pN, σN, hsN, hN, rfl, -⟩ := origin_State_112 hes hu
  obtain ⟨w, hw1, hw, hwl⟩ := step_prem hN 0 rfl
  obtain ⟨pL, σL, hsL, hL, rfl, -⟩ := origin_State_11 hes hw
  exact ⟨pN, σN, hsN, pL, σL, hsL, hN, hL, hul rfl, hwl rfl, by omega⟩

theorem visit_once_proof : visit_once := by
  intro tr hr hlin hres t1 t2 ⟨h1, h2⟩
  obtain ⟨-, hnotin, -, hlock, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pV1, rV1, σV1, hsV1, hV1, rfl, haV1⟩ := act_step trace_disjoint hes h1
  rule_cases mem_rules hV1.mem at haV1
  obtain ⟨pV2, rV2, σV2, hsV2, hV2, rfl, haV2⟩ := act_step trace_disjoint hes h2
  rule_cases mem_rules hV2.mem at haV2
  obtain ⟨pN1, σN1, hsN1, pL1, σL1, hsL1, hN1, hL1, hu1, hw1, hc1⟩ := visit_chain hes hV1
  obtain ⟨pN2, σN2, hsN2, pL2, σL2, hsL2, hN2, hL2, hu2, hw2, hc2⟩ := visit_chain hes hV2
  rcases Nat.lt_trichotomy pL1.length pL2.length with h | h | h
  · exact (no_two hes hl hnotin hlock hL1 hL2 hN1 hN2 hw1 hc2 h).elim
  · rw [h] at hw1
    have eN := (same_step_consume rule_names_nodup hl hN1 hN2 hw1 hw2).1
    rw [eN] at hu1
    have eV := (same_step_consume rule_names_nodup hl hV1 hV2 hu1 hu2).1
    omega
  · exact (no_two hes hl hnotin hlock hL2 hL1 hN2 hN1 hw2 hc1 h).elim

end DesignChoices
