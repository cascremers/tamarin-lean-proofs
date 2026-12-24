/-
  Design document §14 item 31 (D99): `B_impossible` of
  `examples/sapic/fast/feature-progress/mini6.spthy`, on Tamarin's translation of the process
  `new a; !(if a = a then in('r', m); event A() else event B())`.

  `B` is logged by `eventB_0_112`, which consumes the `State_112` that the else branch `ifaa_1_11`
  stored; that step logs `Pred_Not_Eq(a, a)`, which the restriction `predicate_not_eq` forbids.
-/
import Distribution.examples.sapic.fast.feature_progress.mini6.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace mini6

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] MessageIDRule Init newa_0_ p_1_1 ifaa_0_11 inrm_0_111 eventA_0_1111 ifaa_1_11 eventB_0_112

theorem B_impossible_proof : B_impossible := by
  intro tr hr _ hres ⟨t, ht⟩
  obtain ⟨-, hne, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pB, rB, σB, hsB, hB, rfl, haB⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hB.mem at haB
  obtain ⟨u, -, hu, -⟩ := step_prem hB 0 rfl
  obtain ⟨pI, σI, hsI, hI, rfl, -⟩ := origin_State_112 hes hu
  exact hne _ _ _ (step_act trace_disjoint hI 0 rfl) rfl

end mini6
