/-
  Design document §14 item 31 (D99): `A_enforced` of
  `examples/sapic/fast/feature-progress/mini10.spthy`, on Tamarin's translation of the process
  `event A(); in(…, m); event B()` with progress.

  The restriction `progressInit` gives the `Init` step, which logs `ProgressFrom_(prog)`; the
  progress restriction `Progress__to_1` gives `ProgressTo_1(prog)`, which only `eventA_0_` logs,
  together with `A()`.
-/
import Distribution.examples.sapic.fast.feature_progress.mini10.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace mini10

#tamarin_disjointness

attribute [local simp] MessageIDRule Init eventA_0_ inrm_0_1 eventB_0_11

theorem A_enforced_proof : A_enforced := by
  intro tr hr _ hres
  obtain ⟨-, hp1, -, ⟨t, ht⟩, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pI, rI, σI, hsI, hI, rfl, haI⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hI.mem at haI
  obtain ⟨t1, ht1⟩ := hp1 _ _ (step_act trace_disjoint hI 0 rfl)
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes ht1
  rule_cases mem_rules hA.mem at haA
  exact ⟨_, step_act trace_disjoint hA 1 rfl⟩

end mini10
