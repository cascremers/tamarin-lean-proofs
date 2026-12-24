/-
  The twin of `SapicClashInsert` (`Tests/Inputs/contradictions2/SapicClashInsertRenamed.spthy`, scan 2, SAPIC
  track): the process `(event Ins('k', 'fake')) | (lookup 'k' as v in event Got(v) else event Missing())`,
  with the event `Insert` of `SapicClashInsert` renamed `Ins`. Tamarin falsifies `got_fake` and verifies
  `no_got`, and Lean proves both on the translation: renaming an event flips the verdicts (Lean-checked on
  both sides; `SapicClashInsertProofs` proves `got_fake` and refutes `no_got` for the original).

  `Got(v)` is logged by `eventGotv_0_21`, after the lookup `lookupkasv_0_2`, which logs `IsIn('k', v)`
  with the same `v`. By the restriction `set_in`, some step logs `Insert('k', v)`; no rule does.
-/
import Regression.SAPIC.SapicClashInsertRenamed
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace SapicClashInsertRenamed

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init p_0_ eventInskfake_0_1 p_0_11 lookupkasv_0_2 lookupkasv_1_2 eventGotv_0_21 p_0_211 eventMissing_0_22 p_0_221

/-- Tamarin: `no_got (all-traces): verified`. -/
theorem no_got_proof : no_got := by
  intro tr hr _ hres v t ht
  obtain ⟨hin, -, -⟩ := hres
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨pG, rG, σG, hsG, hG, rfl, haG⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hG.mem at haG
  obtain ⟨u, -, hu, -⟩ := step_prem hG 0 rfl
  obtain ⟨pL, σL, hsL, hL, rfl, -⟩ := origin_State_21 hes hu
  obtain ⟨t2, ⟨ht2, -⟩, -⟩ := hin _ _ _ (step_act trace_disjoint hL 0 rfl)
  obtain ⟨pS, rS, σS, hsS, hS, rfl, haS⟩ := act_step trace_disjoint hes ht2
  rule_cases mem_rules hS.mem at haS

/-- Tamarin: `got_fake (exists-trace): falsified - no trace found`. -/
theorem got_fake_refutation : ¬ got_fake := by
  rintro ⟨tr, hr, hl, hres, t, ht⟩
  exact no_got_proof tr hr hl hres _ t ht

end SapicClashInsertRenamed
