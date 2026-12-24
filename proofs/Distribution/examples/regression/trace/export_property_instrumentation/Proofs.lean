/-
  Design document §16 (D70): the seven lemmas Tamarin verifies: `Trigger` and `Consequence` are actions of one instance, and `First` and `Second` log fresh values of different instances of `examples/regression/trace/export-property-instrumentation.spthy`, without hypotheses.
-/
import Distribution.examples.regression.trace.export_property_instrumentation.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace export_property_instrumentation

#tamarin_disjointness

theorem completion {tr : ExecTrace} (h : tr.Reachable transition) {x : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.Trigger x))) : ActionAt tr i (LAction.user (Action.Consequence x)) := by
  obtain ⟨r, σ, b, hr, -, ha, hall⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl | rfl
  · simp only [EmitTogether, List.mem_cons, List.not_mem_nil, or_false, Action.Trigger.injEq, reduceCtorEq] at ha
    subst ha
    exact hall _ (by simp [EmitTogether])
  · simp [EmitFirst] at ha
  · simp [EmitSecond] at ha

theorem completion_required_proof : completion_required := fun _ h _ _ _ _ hi => completion h hi

theorem completion_not_required_for_same_fact_proof : completion_not_required_for_same_fact :=
  fun _ _ _ _ _ _ hi => hi

/-- A `First` and a `Second` log the fresh values of different instances, so not the same value. -/
theorem temporal_equality_uses_rule_ids_proof : temporal_equality_uses_rule_ids := by
  rintro tr h - - ⟨x, i, j, hi, hj, hij⟩
  obtain ⟨r, σ, b, hr, hbi, ha, -⟩ := action_siblings trace_disjoint h hi
  obtain ⟨r', σ', b', hr', hbj, ha', -⟩ := action_siblings trace_disjoint h hj
  rcases mem_rules hr with rfl | rfl | rfl
  · simp [EmitTogether] at ha
  · rcases mem_rules hr' with rfl | rfl | rfl
    · simp [EmitTogether] at ha'
    · simp [EmitFirst] at ha'
    · simp only [EmitFirst, List.mem_singleton, Action.First.injEq] at ha
      simp only [EmitSecond, List.mem_singleton, Action.Second.injEq] at ha'
      (try dsimp only [EmitFirst.x] at ha ha'; rw [freshVec_get _ _ 0 (by decide)] at ha ha')
      have hb := freshValue_inj (ha.symm.trans ha')
      have h1 : EmitFirst.nFresh = 1 := rfl
      have h2 : EmitSecond.nFresh = 1 := rfl
      omega
  · simp [EmitSecond] at ha

theorem induction_composite_proof : induction_composite := fun _ h _ _ _ _ hi _ _ => completion h hi

theorem split_queries_notice_proof : split_queries_notice :=
  fun _ h _ _ => ⟨fun _ _ hi => completion h hi, fun _ _ hj => hj⟩

theorem independent_shadowed_binders_proof : independent_shadowed_binders := by
  rintro tr h - - ⟨z, k, hk, -, -, hno⟩
  exact hno ⟨k, completion h hk⟩

theorem mixed_quantifier_negated_disjunct_proof : mixed_quantifier_negated_disjunct :=
  fun _ h _ _ _ _ hk => .inr (completion h hk)

end export_property_instrumentation
