/-
  Design document §16 (D70): the four lemmas Tamarin verifies: each pair of actions belongs to one instance of `examples/regression/trace/export-refactoring-regressions.spthy`, without hypotheses.
-/
import Distribution.examples.regression.trace.export_refactoring_regressions.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace export_refactoring_regressions

#tamarin_disjointness

theorem axiom_c {tr : ExecTrace} (h : tr.Reachable transition) {x : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.AxiomA x))) : ActionAt tr i (LAction.user (Action.AxiomC x)) := by
  obtain ⟨r, σ, b, hr, -, ha, hall⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · simp [EmitShared] at ha
  · simp only [EmitAxiomEvents, List.mem_cons, List.not_mem_nil, or_false, Action.AxiomA.injEq, reduceCtorEq] at ha
    subst ha
    exact hall _ (by simp [EmitAxiomEvents])
  · simp [Collision] at ha
  · simp [UserCompletion] at ha

theorem identity_axiom_instruments_shared_timepoint_proof : identity_axiom_instruments_shared_timepoint :=
  fun _ h _ _ _ _ ⟨hi, _⟩ => axiom_c h hi

theorem generated_query_id_avoids_source_variable_proof : generated_query_id_avoids_source_variable :=
  fun _ h _ _ _ _ ⟨hi, _⟩ => axiom_c h hi

theorem generated_rule_id_avoids_source_variable_proof : generated_rule_id_avoids_source_variable := by
  intro tr h _ _ x i hi
  obtain ⟨r, σ, b, hr, -, ha, hall⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · simp [EmitShared] at ha
  · simp [EmitAxiomEvents] at ha
  · simp only [Collision, List.mem_cons, List.not_mem_nil, or_false, Action.CollisionA.injEq, reduceCtorEq] at ha
    subst ha
    exact hall _ (by simp [Collision])
  · simp [UserCompletion] at ha

theorem internal_completion_avoids_user_event_proof : internal_completion_avoids_user_event := by
  intro tr h _ _ x i hi
  obtain ⟨r, σ, b, hr, -, ha, hall⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · simp [EmitShared] at ha
  · simp [EmitAxiomEvents] at ha
  · simp [Collision] at ha
  · simp only [UserCompletion, List.mem_cons, List.not_mem_nil, or_false, Action.UserTrigger.injEq, reduceCtorEq,
      false_or] at ha
    subst ha
    exact hall _ (by simp [UserCompletion])

end export_refactoring_regressions
