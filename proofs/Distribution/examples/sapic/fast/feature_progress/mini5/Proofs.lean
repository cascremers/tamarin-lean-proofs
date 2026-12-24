/-
  Design document §14 item 31 (D99): `B_impossible` of
  `examples/sapic/fast/feature-progress/mini5.spthy`, on Tamarin's translation of the process
  `new s; (insert s, 'HELLO' || lookup s as x in (if x = 'HELLO' then event A() else event B())
  else event C())`.

  `B` is logged by `eventB_0_1212`, after the else branch `ifxHELLO_1_121` (which logs
  `Pred_Not_Eq(x, 'HELLO')`) and the lookup `lookupsasx_0_12` (which logs `IsIn(s, x)`), with the
  same `s` and `x` along the state facts. By the restriction `set_in`, some step logs
  `Insert(s, x)`; only `insertsHELLO_0_11` does, with `x = 'HELLO'`, against `predicate_not_eq`.
-/
import Distribution.examples.sapic.fast.feature_progress.mini5.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace mini5

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] MessageIDRule insertsHELLO_0_11 Init lookupsasx_0_12 ifxHELLO_0_121 eventA_0_1211 ifxHELLO_1_121 eventB_0_1212 lookupsasx_1_12 eventC_0_122

theorem B_impossible_proof : B_impossible := by
  intro tr hr _ hres ⟨t, ht⟩
  obtain ⟨hin, -, -, hne, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pB, rB, σB, hsB, hB, rfl, haB⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hB.mem at haB
  obtain ⟨u, -, hu, -⟩ := step_prem hB 0 rfl
  obtain ⟨pE, σE, hsE, hE, rfl, -, -, hxE⟩ := origin_State_1212 hes hu
  obtain ⟨v, -, hv, -⟩ := step_prem hE 0 rfl
  obtain ⟨pL, σL, hsL, hL, rfl, -, -, hxL⟩ := origin_State_121 hes hv
  obtain ⟨t2, ⟨ht2, -⟩, -⟩ := hin _ _ _ (step_act trace_disjoint hL 0 rfl)
  obtain ⟨pS, rS, σS, hsS, hS, rfl, haS⟩ := act_step trace_disjoint hes ht2
  rule_cases mem_rules hS.mem at haS
  simp only [insertsHELLO_0_11, List.mem_cons, Action.Insert.injEq, reduceCtorEq, false_or,
    List.not_mem_nil, or_false] at haS
  exact hne _ _ _ (step_act trace_disjoint hE 0 rfl) (by rw [← hxL, ← haS.2])

end mini5
