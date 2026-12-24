/-
  Tamarin's SAPIC translation reads a user event named `Pred_Eq` as the condition of an `if`
  (`Tests/Inputs/contradictions2/SapicClashPredEq.spthy`, scan 2, SAPIC track).

  The process `(in(<x, y>); event Pred_Eq(x, y); event Got(x, y)) | (in(z); if z = 'a' then event A())`
  receives arbitrary `x` and `y`, so in the process semantics `got_eq` is false. The translation of the `if`
  logs `Pred_Eq(z, 'a')` and states the restriction `predicate_eq` (`Pred_Eq(a, b) ⇒ a = b`), which also
  applies to the user's event: Tamarin (default options, no well-formedness warning) verifies `got_eq` and
  falsifies `got_neq`, and Lean proves both on the translation (below). With the event renamed `PE`
  (`SapicClashPredEqRenamed`) Tamarin falsifies `got_eq` and verifies `got_neq`, and Lean proves both
  (`SapicClashPredEqRenamedProofs`). A translation that differs from the process semantics (D99 trusts
  it), not a conflict between Tamarin and Lean.

  `Got(x, y)` is logged by `eventGotxy_0_111`, which consumed `State_111(x, y)`, stored by the step of the
  user's event `eventPredEqxy_0_11`, which logged `Pred_Eq(x, y)`; `predicate_eq` gives `x = y`.
-/
import Regression.SAPIC.SapicClashPredEq
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace SapicClashPredEq

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init p_0_ inxy_0_1 eventPredEqxy_0_11 eventGotxy_0_111 p_0_1111 inz_0_2 ifza_0_21 ifza_1_21 eventA_0_211 p_0_2111 p_0_212

/-- Tamarin: `got_eq (all-traces): verified`. -/
theorem got_eq_proof : got_eq := by
  intro tr hr _ hres x y t ht
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨heq, -, -⟩ := hres
  obtain ⟨pG, rG, σG, hsG, hG, rfl, haG⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hG.mem at haG
  simp at haG
  obtain ⟨u, -, hu, -⟩ := step_prem hG 0 rfl
  obtain ⟨pE, σE, hsE, hE, rfl, ex, ey⟩ := origin_State_111 hes hu
  have h := heq _ _ _ (step_act trace_disjoint hE 0 rfl)
  rw [haG.1, haG.2, ← ex, ← ey]
  exact h

/-- Tamarin: `got_neq (exists-trace): falsified - no trace found`. -/
theorem got_neq_refutation : ¬ got_neq := by
  rintro ⟨tr, hr, hl, hres, x, y, t, ht, hne⟩
  exact hne (got_eq_proof tr hr hl hres x y t ht)

end SapicClashPredEq
