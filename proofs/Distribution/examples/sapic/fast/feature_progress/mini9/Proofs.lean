/-
  Design document §14 item 31 (D99): `A_or_B` of
  `examples/sapic/fast/feature-progress/mini9.spthy`, on Tamarin's translation of the process
  `event Start(); ((out('r', 'Help') + (in('c', m); event B())) || (in('r', 'Help'); event A()))`
  with progress and a reliable channel `'r'`.

  The `Init` step (restriction `progressInit`) logs `ProgressFrom_(prog)`. Its progress restriction
  gives `ProgressTo_1111(prog)` or `ProgressTo_11211(prog)`. The second is logged with `B()`. The
  first is logged by the output `outrHelp_0_111` with `Send(mid, 'Help')`; by `reliable`, a step
  of `inrHelp_0_12` logs `Receive(mid, 'Help')` and `ProgressFrom_121(prog')`, and its progress
  restriction gives `ProgressTo_1211(prog')`, which is logged with `A()`.
-/
import Distribution.examples.sapic.fast.feature_progress.mini9.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace mini9

#tamarin_disjointness

attribute [local simp] MessageIDRule Init eventStart_0_ outrHelp_0_111 incm_0_112 eventB_0_1121 p_0_1 inrHelp_0_12 eventA_0_121

theorem A_or_B_proof : A_or_B := by
  intro tr hr _ hres _ _
  obtain ⟨-, hp1, -, hp121, ⟨t, ht⟩, hrel, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pI, rI, σI, hsI, hI, rfl, haI⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hI.mem at haI
  rcases hp1 _ _ (step_act trace_disjoint hI 0 rfl) with ⟨t1, ht1⟩ | ⟨t1, ht1⟩
  · obtain ⟨pO, rO, σO, hsO, hO, rfl, haO⟩ := act_step trace_disjoint hes ht1
    rule_cases mem_rules hO.mem at haO
    obtain ⟨j, hj, -⟩ := hrel _ _ _ (step_act trace_disjoint hO 1 rfl)
    obtain ⟨pR, rR, σR, hsR, hR, rfl, haR⟩ := act_step trace_disjoint hes hj
    rule_cases mem_rules hR.mem at haR
    obtain ⟨t2, ht2⟩ := hp121 _ _ (step_act trace_disjoint hR 0 rfl)
    obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes ht2
    rule_cases mem_rules hA.mem at haA
    exact .inl ⟨_, step_act trace_disjoint hA 1 rfl⟩
  · obtain ⟨pB, rB, σB, hsB, hB, rfl, haB⟩ := act_step trace_disjoint hes ht1
    rule_cases mem_rules hB.mem at haB
    exact .inr ⟨_, step_act trace_disjoint hB 1 rfl⟩

end mini9
