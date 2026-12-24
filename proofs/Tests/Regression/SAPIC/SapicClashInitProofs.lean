/-
  Tamarin's SAPIC translation reads a user event `Init()` as the action of its own `Init` rule
  (`Tests/Inputs/contradictions2/SapicClashInit.spthy`, scan 2, SAPIC track).

  The process `!(in(x); event Init(); event Got(x))` reaches `Got` after one input. The translation logs
  `Init()` in its `Init` rule, which starts the process, and restricts traces to one `Init()`
  (`single_session`); the user event logs the same action. So a trace that reaches `Got` has two steps with
  `Init()`, and Tamarin (default options, no well-formedness warning) falsifies `one_got` and `two_got`.
  Lean agrees on the translation (below); with the event renamed `Start()` both lemmas hold
  (`SapicClashInitRenamedProofs`, Lean-checked on the translation). A translation that differs from the
  process semantics (D99 trusts it), not a conflict between Tamarin and Lean.

  `Got(x)` is logged by `eventGotx_0_111`, which consumed `State_111(x)`, stored by the user event's step
  `eventInit_0_11` (action `Init()`); going back along the state facts (`in`, the replication, `p_0_`) to
  the `Init` rule's step, which comes strictly earlier and also logs `Init()`, against `single_session`.
-/
import Regression.SAPIC.SapicClashInit
import Distribution.Shared.SAPIC.FeatureTests

open DY Tamarin Tamarin.SapicF

namespace SapicClashInit

#tamarin_disjointness

#sapicf_origin_kit

attribute [local simp] Init p_0_ p_1_ inx_0_1 eventInit_0_11 eventGotx_0_111 p_0_1111

/-- No trace satisfying the restrictions has `Got(x)`. -/
theorem no_got (tr : ExecTrace) (hr : tr.Reachable transition) (hres : Restrictions tr) (x : Bytes)
    (t : Nat) (ht : ActionAt tr t (LAction.user (Action.Got x))) : False := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint hr
  obtain ⟨hss, -⟩ := hres
  obtain ⟨pG, rG, σG, hsG, hG, rfl, haG⟩ := act_step trace_disjoint hes ht
  rule_cases mem_rules hG.mem at haG
  obtain ⟨u, hu0, hu, -⟩ := step_prem hG 0 rfl
  obtain ⟨pE, σE, hsE, hE, rfl, -⟩ := origin_State_111 hes hu
  obtain ⟨u1, hu10, hu1, -⟩ := step_prem hE 0 rfl
  obtain ⟨pI, σI, hsI, hI, rfl, -⟩ := origin_State_11 hes hu1
  obtain ⟨u2, hu20, hu2, -⟩ := step_prem hI 0 rfl
  obtain ⟨p1, σ1, hs1, h1, rfl⟩ := origin_State_1 hes hu2
  obtain ⟨u3, hu30, hu3, -⟩ := step_prem h1 0 rfl
  obtain ⟨p0, σ0, hs0, h0, rfl⟩ := origin_Semistate_1 hes hu3
  obtain ⟨u4, hu40, hu4, -⟩ := step_prem h0 0 rfl
  obtain ⟨pS, σS, hsS, hS, rfl⟩ := origin_State_ hes hu4
  have heq := hss _ _ ⟨step_act trace_disjoint hS 0 rfl, step_act trace_disjoint hE 0 rfl⟩
  simp at heq hu0 hu10 hu20 hu30 hu40
  omega

/-- Tamarin: `one_got (exists-trace): falsified - no trace found`. -/
theorem one_got_refutation : ¬ one_got := by
  rintro ⟨tr, hr, -, hres, x, t, ht⟩
  exact no_got tr hr hres x t ht

/-- Tamarin: `two_got (exists-trace): falsified - no trace found`. -/
theorem two_got_refutation : ¬ two_got := by
  rintro ⟨tr, hr, -, hres, x, y, t, s, ⟨ht, -⟩, -⟩
  exact no_got tr hr hres x t ht

end SapicClashInit
