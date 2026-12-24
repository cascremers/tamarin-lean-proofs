/-
  Design document §14 item 31 (D99): `ANotReachable` of
  `examples/sapic/fast/feature-locking-restriction/locking-restriction.spthy`, on Tamarin's
  translation of the process `lock 'P'; lock 'P'; event A(); unlock 'P'`.

  `A` is logged by `eventA_0_111`, after the second lock `lockP_0_11` (`Lock('1', l', 'P')`), which
  comes after the first lock `lockP_0_` (`Lock_0('0', l, 'P')`) along the state facts. The
  restriction `locking_0` says that every `Lock(…, 'P')` comes no later than the `Lock_0` of the
  first lock, which was never unlocked.
-/
import Distribution.examples.sapic.fast.feature_locking_restriction.locking_restriction.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace LockingRestriction

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init lockP_0_ P_0_1 lockP_0_11 eventA_0_111 unlockP_0_1111 p_0_11111

theorem ANotReachable_proof : ANotReachable := by
  intro tr hr _ hres ⟨t, ht⟩
  obtain ⟨-, -, hl0, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hA.mem at haA
  obtain ⟨u, -, hu, -⟩ := step_prem hA 0 rfl
  obtain ⟨pL1, σL1, hsL1, hL1, rfl, -, -⟩ := origin_State_111 hes hu
  obtain ⟨v, hv1, hv, -⟩ := step_prem hL1 0 rfl
  obtain ⟨pP, σP, hsP, hP, rfl, -⟩ := origin_State_11 hes hv
  obtain ⟨w, hw1, hw, -⟩ := step_prem hP 0 rfl
  obtain ⟨pL0, σL0, hsL0, hL0, rfl, -⟩ := origin_State_1 hes hw
  have := hl0 _ _ _ _ _ _ _ ⟨step_act trace_disjoint hL0 0 rfl, step_act trace_disjoint hL1 1 rfl⟩
  have e0 : lockP_0_.nFresh = 1 := rfl
  have e1 : lockP_0_11.nFresh = 1 := rfl
  have e2 : P_0_1.nFresh = 0 := rfl
  omega

end LockingRestriction
