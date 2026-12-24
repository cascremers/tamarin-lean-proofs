/-
  Design document §14 item 31 (D99): `A_forced` of
  `examples/sapic/fast/feature-progress/mini7.spthy`, on Tamarin's translation of the process
  `event A(); !(event B() + (!event C()))` with progress.

  The restriction `progressInit` gives the `Init` step, which logs `ProgressFrom_(prog)`; the
  progress restriction `Progress__to_1` gives `ProgressTo_1(prog)`, which only `eventA_0_` logs,
  together with `A()`.
-/
import Distribution.examples.sapic.fast.feature_progress.mini7.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace mini7

#tamarin_disjointness

attribute [local simp] MessageIDRule Init eventA_0_ p_1_1 p_0_112 p_1_112 eventB_0_111

theorem A_forced_proof : A_forced := by
  intro tr hr _ hres
  obtain ⟨-, hp1, -, ⟨t, ht⟩, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pI, rI, σI, hsI, hI, rfl, haI⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hI.mem at haI
  obtain ⟨t1, ht1⟩ := hp1 _ _ (step_act trace_disjoint hI 0 rfl)
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes ht1
  rule_cases mem_rules hA.mem at haA
  exact ⟨_, step_act trace_disjoint hA 1 rfl⟩

end mini7
