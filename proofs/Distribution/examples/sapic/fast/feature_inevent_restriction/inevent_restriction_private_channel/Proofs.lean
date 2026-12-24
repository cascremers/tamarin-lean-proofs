/-
  Design document §14 item 31 (D99): `test` of
  `examples/sapic/fast/feature-inevent-restriction/inevent-restriction-private-channel.spthy`, on
  Tamarin's translation of the process `event A(); in('c', 'a'); event B()`.

  `B` is logged by `eventB_0_11`, after an input that stored `Let_11('a')`: either the private
  receive `inca_0_1`, which consumes a `Message('c', x)` that no rule stores, or the public input
  `inca_2_1` (`ChannelIn(<'c', x>)`), which comes after `eventA_0_` along the state facts. That
  `eventA_0_` step is the one that logged the given `A`: both consume the `State_()` of `Init`, which
  runs once (`single_session`). The restriction `in_event` gives a `K(<'c', x>)` before the input,
  after which no `Event()` (logged with `A`) happened before the input; so it is between `A` and `B`.
-/
import Distribution.examples.sapic.fast.feature_inevent_restriction.inevent_restriction_private_channel.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace InEventRestrictionPrivateChannel

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init eventA_0_ inca_0_1 inca_1_1 inca_2_1 inca_3_1 eventB_0_11 p_0_111

theorem test_proof : test := by
  intro tr hr hlin hres a b ⟨ha, hb⟩
  obtain ⟨hss, hie, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes ha
  rule_cases mem_rules hA.mem at haA
  obtain ⟨pB, rB, σB, hsB, hB, rfl, haB⟩ := act_step trace_disjoint hes hb
  rule_cases mem_rules hB.mem at haB
  obtain ⟨u, hu1, hu, -⟩ := step_prem hB 0 rfl
  -- the step that stored `State_11()` consumed a `Let_11('a')`, stored before it
  obtain ⟨pS, hpS, v, hv1, hv⟩ : ∃ pS : List (Entry Fact Action), pS.length < u ∧ ∃ v, v < pS.length ∧
      es[v]? = some (.st (.user (Fact.Let_11 (pub "a")))) := by
    rcases origin_State_11 hes hu with ⟨pS, σS, hsS, hS, rfl⟩ | ⟨pS, σS, hsS, hS, rfl⟩
    · obtain ⟨v, hv1, hv, -⟩ := step_prem hS 0 rfl
      exact ⟨pS, by simp [inca_1_1], v, hv1, hv⟩
    · obtain ⟨v, hv1, hv, -⟩ := step_prem hS 0 rfl
      exact ⟨pS, by simp [inca_3_1], v, hv1, hv⟩
  rcases origin_Let_11 hes hv with ⟨pM, σM, hsM, hM, rfl, -⟩ | ⟨pC, σC, hsC, hC, rfl, -⟩
  · obtain ⟨m, -, hm, -⟩ := step_prem hM 1 rfl
    exact (origin_Message hes hm).elim
  obtain ⟨w, hw1, hw, hwl⟩ := step_prem hC 0 rfl
  obtain ⟨pA', σA', hsA', hA', rfl⟩ := origin_State_1 hes hw
  -- the `eventA_0_` step of the chain is the one at `a`
  obtain ⟨y, -, hy, hyl⟩ := step_prem hA' 0 rfl
  obtain ⟨z, -, hz, hzl⟩ := step_prem hA 0 rfl
  obtain ⟨pI1, σI1, hsI1, hI1, rfl⟩ := origin_State_ hes hy
  obtain ⟨pI2, σI2, hsI2, hI2, rfl⟩ := origin_State_ hes hz
  have e := hss _ _ ⟨step_act trace_disjoint hI1 0 rfl, step_act trace_disjoint hI2 0 rfl⟩
  rw [show pI1.length + Init.nFresh + 1 + 0 = pI2.length + Init.nFresh + 1 + 0 by omega] at hyl
  have eA := (same_step_consume rule_names_nodup hl hA' hA (hyl rfl) (hzl rfl)).1
  obtain ⟨t2, ⟨⟨hk, h23⟩, hev⟩, -⟩ := hie _ _ (step_act trace_disjoint hC 0 rfl)
  have e0 : eventA_0_.nFresh = 0 := rfl
  have e1 : inca_2_1.nFresh = 0 := rfl
  have e3 : eventB_0_11.nFresh = 0 := rfl
  rcases hev _ (step_act trace_disjoint hA 1 rfl) with h | h
  · exact ⟨t2, _, ⟨hk, h⟩, by omega⟩
  · omega

end InEventRestrictionPrivateChannel
