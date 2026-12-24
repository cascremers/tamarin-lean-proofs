/-
  Design document §14 item 31 (D99): `A_once` of `examples/sapic/fast/basic/reliable-channel.spthy`,
  on Tamarin's translation of the process `(in('r', m); event A()) + !(in('r', m); event B())` with a
  reliable channel `'r'` (without progress).

  Each `A` is logged by a step of `eventA_0_11`, which consumes a `State_11` that a step of
  `inrm_0_1` stored, which consumed the `State_()` of `Init`. `Init` runs once (`single_session`),
  so two `A` steps lead back to the same `State_()`; by linearity, to the same `inrm_0_1` step, and
  so to the same `State_11` and the same `A` step.
-/
import Distribution.examples.sapic.fast.basic.reliable_channel.Theory
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace reliableChannels

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] MessageIDRule Init inrm_0_1 eventA_0_11 p_0_111 p_0_2 p_1_2 inrm_0_21 eventB_0_211 p_0_2111

theorem A_once_proof : A_once := by
  intro tr hr hlin hres ⟨t1, t2, ⟨h1, h2⟩, hne⟩
  obtain ⟨hss, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨pA1, rA1, σA1, hsA1, hA1, rfl, haA1⟩ := act_step trace_disjoint hes h1
  rule_cases mem_rules hA1.mem at haA1
  obtain ⟨pA2, rA2, σA2, hsA2, hA2, rfl, haA2⟩ := act_step trace_disjoint hes h2
  rule_cases mem_rules hA2.mem at haA2
  obtain ⟨u1, -, hu1, hl1⟩ := step_prem hA1 0 rfl
  obtain ⟨u2, -, hu2, hl2⟩ := step_prem hA2 0 rfl
  obtain ⟨pN1, σN1, hsN1, hN1, rfl, -⟩ := origin_State_11 hes hu1
  obtain ⟨pN2, σN2, hsN2, hN2, rfl, -⟩ := origin_State_11 hes hu2
  obtain ⟨v1, -, hv1, hlv1⟩ := step_prem hN1 0 rfl
  obtain ⟨v2, -, hv2, hlv2⟩ := step_prem hN2 0 rfl
  obtain ⟨pI1, σI1, hsI1, hI1, rfl⟩ := origin_State_ hes hv1
  obtain ⟨pI2, σI2, hsI2, hI2, rfl⟩ := origin_State_ hes hv2
  have e := hss _ _ ⟨step_act trace_disjoint hI1 0 rfl, step_act trace_disjoint hI2 0 rfl⟩
  rw [show pI1.length + Init.nFresh + 1 + 0 = pI2.length + Init.nFresh + 1 + 0 by omega] at hlv1
  have eN := (same_step_consume rule_names_nodup hl hN1 hN2 (hlv1 rfl) (hlv2 rfl)).1
  rw [eN] at hl1
  have eA := (same_step_consume rule_names_nodup hl hA1 hA2 (hl1 rfl) (hl2 rfl)).1
  exact hne (by omega)

end reliableChannels
