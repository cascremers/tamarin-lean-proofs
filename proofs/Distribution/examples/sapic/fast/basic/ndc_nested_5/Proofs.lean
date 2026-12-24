/-
  Design document §14 item 31 (D99): `oneEventAlways` of `examples/sapic/fast/basic/ndc-nested-5.spthy`,
  on Tamarin's translation of the process `(event A() + (!event B())) + ((!event C()) + (!event D() + (!event E())))` with progress.

  `Init` (restriction `progressInit`) logs `ProgressFrom_(prog)`; its progress restriction gives
  `ProgressTo_111`, `ProgressTo_1211`, `ProgressTo_2111`, `ProgressTo_22111` or `ProgressTo_221211`, logged
  with `A`, `B`, `C`, `D` or `E`.
-/
import Distribution.examples.sapic.fast.basic.ndc_nested_5.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace nestedNDC5

#tamarin_disjointness

attribute [local simp] MessageIDRule p_1_12 p_1_21 p_1_22 p_0_2212 p_1_2212 eventD_0_2211 Init p_0_12 p_0_21 p_0_22 eventA_0_11

theorem oneEventAlways_proof : oneEventAlways := by
  intro tr hr _ hres
  obtain ⟨-, hp, ⟨t, ht⟩, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pI, rI, σI, hsI, hI, rfl, haI⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hI.mem at haI
  rcases hp _ _ (step_act trace_disjoint hI 0 rfl) with ⟨t1, ht1⟩ | ⟨t1, ht1⟩ | ⟨t1, ht1⟩ | ⟨t1, ht1⟩ | ⟨t1, ht1⟩ <;>
    obtain ⟨pE, rE, σE, hsE, hE, rfl, haE⟩ := act_step trace_disjoint hes ht1 <;>
    rule_cases mem_rules hE.mem at haE
  · exact .inl (.inl (.inl (.inl ⟨_, step_act trace_disjoint hE 1 rfl⟩)))
  · exact .inl (.inl (.inl (.inr ⟨_, step_act trace_disjoint hE 1 rfl⟩)))
  · exact .inl (.inl (.inr ⟨_, step_act trace_disjoint hE 1 rfl⟩))
  · exact .inl (.inr ⟨_, step_act trace_disjoint hE 1 rfl⟩)
  · exact .inr ⟨_, step_act trace_disjoint hE 1 rfl⟩

end nestedNDC5
