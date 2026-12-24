/-
  Design document §16 (D70): `existential_constraint_scope` and its reversed form: `A2` and `E2` are actions of one instance of `examples/regression/trace/export-constraint-scope.spthy`, without hypotheses.
-/
import Distribution.examples.regression.trace.export_constraint_scope.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace export_constraint_scope

#tamarin_disjointness

theorem a2_e2 {tr : ExecTrace} (h : tr.Reachable transition) {u v : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.A2 u v))) : ActionAt tr i (LAction.user (Action.E2 u v)) := by
  obtain ⟨r, σ, b, hr, -, ha, hall⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl
  simp only [EmitPair, List.mem_cons, List.not_mem_nil, or_false, Action.A2.injEq, reduceCtorEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  exact hall _ (by simp [EmitPair])

theorem existential_constraint_scope_proof : existential_constraint_scope :=
  fun _ h _ _ _ _ _ ⟨hi, _⟩ => a2_e2 h hi

theorem existential_constraint_scope_reversed_proof : existential_constraint_scope_reversed :=
  fun _ h _ _ _ _ _ ⟨hi, _⟩ => a2_e2 h hi

end export_constraint_scope
