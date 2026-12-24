/-
  Design document §14 item 31 (D99): `intuitiveTest` of
  `examples/sapic/fast/feature-ass-immediate/test-channelin.spthy`, on Tamarin's translation of the
  process `new x; out(x); in(=x); event A()`.

  `A` is logged by `eventA_0_111`, after the input `inx_0_11` (`ChannelIn(x')`) along the state
  facts; the restriction `in_event` gives a `K(x')` before the input.
-/
import Distribution.examples.sapic.fast.feature_ass_immediate.test_channelin.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace AssImmediateChannelIn

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init newx_0_ outx_0_1 inx_0_11 inx_1_11 eventA_0_111 p_0_1111

theorem intuitiveTest_proof : intuitiveTest := by
  intro tr hr _ hres a ha
  obtain ⟨-, hie, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes ha
  rule_cases mem_rules hA.mem at haA
  obtain ⟨u, hu1, hu, -⟩ := step_prem hA 0 rfl
  obtain ⟨pL, σL, hsL, hL, rfl, -⟩ := origin_State_111 hes hu
  obtain ⟨v, hv1, hv, -⟩ := step_prem hL 0 rfl
  obtain ⟨pC, σC, hsC, hC, rfl, -, -⟩ := origin_Let_111 hes hv
  obtain ⟨t2, ⟨⟨hk, h23⟩, -⟩, -⟩ := hie _ _ (step_act trace_disjoint hC 0 rfl)
  have e1 : inx_0_11.nFresh = 0 := rfl
  have e2 : inx_1_11.nFresh = 0 := rfl
  have e3 : eventA_0_111.nFresh = 0 := rfl
  exact ⟨t2, _, hk, by omega⟩

end AssImmediateChannelIn
