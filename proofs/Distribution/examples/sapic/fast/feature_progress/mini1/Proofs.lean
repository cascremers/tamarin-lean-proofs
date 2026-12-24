/-
  Design document §14 item 31 (D99): `B_impossible` of
  `examples/sapic/fast/feature-progress/mini1.spthy`, on Tamarin's translation of the process
  `(in('r', m); event A()) + (new n; out('r', n); event B())` with a reliable channel `'r'`.

  `B` is logged by `eventB_0_211`, which consumes the `State_211` that the `out('r', n)` step
  `newn_0_2` stored; that step logs `Send(mid, n)`, so by the restriction `reliable` a step of
  `inrm_0_1` logs `Receive(mid, n)`. Both steps consume a `State_` fact, which only `Init` stores,
  and `Init` runs once (`single_session`): both consume the same fact, which linearity forbids.
-/
import Distribution.examples.sapic.fast.feature_progress.mini1.Theory
import Distribution.Shared.SAPIC.FeatureTests
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin Tamarin.SapicF

namespace mini1

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] MessageIDRule Init inrm_0_1 eventA_0_11 newn_0_2 eventB_0_211

theorem B_impossible_proof : B_impossible := by
  intro tr hr hlin hres ⟨t, ht⟩
  obtain ⟨hss, -, -, hrel, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pB, rB, σB, hsB, hB, rfl, haB⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hB.mem at haB
  obtain ⟨u, -, hu, -⟩ := step_prem hB 0 rfl
  obtain ⟨pN, σN, hsN, hN, rfl, -, -⟩ := origin_State_211 hes hu
  obtain ⟨j, hj, -⟩ := hrel _ _ _ (step_act trace_disjoint hN 0 rfl)
  obtain ⟨pR, rR, σR, hsR, hR, rfl, haR⟩ := act_step trace_disjoint hes hj
  rule_cases mem_rules hR.mem at haR
  obtain ⟨v, -, hv, hvl⟩ := step_prem hR 0 rfl
  obtain ⟨w, -, hw, hwl⟩ := step_prem hN 0 rfl
  obtain ⟨pI1, σI1, hsI1, hI1, rfl, -⟩ := origin_State_ hes hv
  obtain ⟨pI2, σI2, hsI2, hI2, rfl, -⟩ := origin_State_ hes hw
  have e := hss _ _ ⟨step_act trace_disjoint hI1 1 rfl, step_act trace_disjoint hI2 1 rfl⟩
  have hvw : pI1.length + Init.nFresh + 1 + 0 = pI2.length + Init.nFresh + 1 + 0 := by omega
  rw [hvw] at hvl
  have := congrArg Rule.name (same_step_consume rule_names_nodup hl hR hN (hvl rfl) (hwl rfl)).2
  simp [inrm_0_1, newn_0_2] at this

end mini1
