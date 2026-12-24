/-
  Design document §14 item 31 (D99): `A_before_C` of `examples/sapic/fast/feature-predicates/binding.spthy`,
  on Tamarin's translation of the process `new a; (event A(a) | if Added(a) then event C())` with the
  predicate `Added(x) <=> Ex #a. A(x)@a & #a < #NOW`.

  `C` is logged by `eventC_0_121`, which consumes the `State_121(a)` of the then branch
  `ifAddeda_0_12`; that step logs `Restr_ifAddeda_0_12_1(a)`, whose restriction is the predicate:
  `A(a)` was logged before.
-/
import Distribution.examples.sapic.fast.feature_predicates.binding.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace PredicatesBinding

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init newa_0_ p_0_1 eventAa_0_11 p_0_111 ifAddeda_0_12 ifAddeda_1_12 eventC_0_121 p_0_1211 p_0_122

theorem A_before_C_proof : A_before_C := by
  intro tr hr _ hres c hc
  obtain ⟨hif, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pC, rC, σC, hsC, hC, rfl, haC⟩ := act_step trace_disjoint hes hc
  rule_cases mem_rules hC.mem at haC
  obtain ⟨u, -, hu, -⟩ := step_prem hC 0 rfl
  obtain ⟨pI, σI, hsI, hI, rfl, -⟩ := origin_State_121 hes hu
  obtain ⟨a, ha, -⟩ := hif _ _ (step_act trace_disjoint hI 0 rfl)
  exact ⟨a, _, ha⟩

end PredicatesBinding
