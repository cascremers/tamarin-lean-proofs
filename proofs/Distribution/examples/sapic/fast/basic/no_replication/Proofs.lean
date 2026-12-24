/-
  Design document §14 item 31 (D99): `onlyOneSecret` of `examples/sapic/fast/basic/no-replication.spthy`,
  on Tamarin's translation of the process `new s; event Secret(s); out(s); 0`.

  `Secret(s)` is logged by `eventSecrets_0_1`, which consumes the `State_1(s)` that a step of
  `news_0_` stored with its fresh `s`; that step consumed the `State_()` of `Init`, which runs once
  (`single_session`). So two `Secret` events go back to the same `news_0_` step (linearity), whose
  fresh value is the secret of both.
-/
import Distribution.examples.sapic.fast.basic.no_replication.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace NoReplication

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init news_0_ eventSecrets_0_1 outs_0_11 p_0_111

theorem onlyOneSecret_proof : onlyOneSecret := by
  intro tr hr hlin hres i j x y ⟨h1, h2⟩
  obtain ⟨hss, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pE1, rE1, σE1, hsE1, hE1, rfl, haE1⟩ := act_step trace_disjoint hes h1
  rule_cases mem_rules hE1.mem at haE1
  obtain ⟨pE2, rE2, σE2, hsE2, hE2, rfl, haE2⟩ := act_step trace_disjoint hes h2
  rule_cases mem_rules hE2.mem at haE2
  simp only [eventSecrets_0_1, List.mem_singleton, Action.Secret.injEq] at haE1 haE2
  subst haE1 haE2
  obtain ⟨u1, -, hu1, -⟩ := step_prem hE1 0 rfl
  obtain ⟨u2, -, hu2, -⟩ := step_prem hE2 0 rfl
  obtain ⟨pN1, σN1, hsN1, hN1, rfl, hx1⟩ := origin_State_1 hes hu1
  obtain ⟨pN2, σN2, hsN2, hN2, rfl, hx2⟩ := origin_State_1 hes hu2
  obtain ⟨v1, -, hv1, hl1⟩ := step_prem hN1 0 rfl
  obtain ⟨v2, -, hv2, hl2⟩ := step_prem hN2 0 rfl
  obtain ⟨pI1, σI1, hsI1, hI1, rfl⟩ := origin_State_ hes hv1
  obtain ⟨pI2, σI2, hsI2, hI2, rfl⟩ := origin_State_ hes hv2
  have e := hss _ _ ⟨step_act trace_disjoint hI1 0 rfl, step_act trace_disjoint hI2 0 rfl⟩
  rw [show pI1.length + Init.nFresh + 1 + 0 = pI2.length + Init.nFresh + 1 + 0 by omega] at hl1
  have eN := (same_step_consume rule_names_nodup hl hN1 hN2 (hl1 rfl) (hl2 rfl)).1
  rw [← hx1, ← hx2, eN]

end NoReplication
