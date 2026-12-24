/-
  Design document §14 item 31 (D99): `oneEventAlways` of `examples/sapic/fast/basic/ndc-nested-4.spthy`,
  built separately (its theory is also named `nestedNDC3`), on Tamarin's translation of the process `event A() + ((!event B()) + (!event C()))` with progress.

  `Init` (restriction `progressInit`) logs `ProgressFrom_(prog)`; its progress restriction gives
  `ProgressTo_11`, `ProgressTo_2111` or `ProgressTo_2211`, logged with `A`, `B` or `C`.
-/
import Distribution.examples.sapic.fast.basic.ndc_nested_4.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace nestedNDC3

#tamarin_disjointness

attribute [local simp] MessageIDRule p_1_21 p_1_22 Init p_0_21 p_0_22 eventA_0_1

theorem oneEventAlways_proof : oneEventAlways := by
  intro tr hr _ hres
  obtain ⟨-, hp, ⟨t, ht⟩, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pI, rI, σI, hsI, hI, rfl, haI⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hI.mem at haI
  rcases hp _ _ (step_act trace_disjoint hI 0 rfl) with ⟨t1, ht1⟩ | ⟨t1, ht1⟩ | ⟨t1, ht1⟩ <;>
    obtain ⟨pE, rE, σE, hsE, hE, rfl, haE⟩ := act_step trace_disjoint hes ht1 <;>
    rule_cases mem_rules hE.mem at haE
  · exact .inl (.inl ⟨_, step_act trace_disjoint hE 1 rfl⟩)
  · exact .inl (.inr ⟨_, step_act trace_disjoint hE 1 rfl⟩)
  · exact .inr ⟨_, step_act trace_disjoint hE 1 rfl⟩

end nestedNDC3
