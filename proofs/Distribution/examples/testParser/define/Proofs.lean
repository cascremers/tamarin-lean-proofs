/-
  Design document §16 (D70): the negations of the exists-trace lemmas `reachA`, `reachB`, `reachC`,
  `reachDorC` and `reachDandC` of `examples/testParser/define.spthy`, which Tamarin falsifies,
  without hypotheses. Without `#ifdef` flags the theory has only the rules `testnoA` and `testnoB`,
  so no trace logs `A`, `B`, `C`, `D` or `DC`.
-/
import Distribution.examples.testParser.define.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace define

#tamarin_disjointness

/-- Only `NoA` and `NoB` are logged. -/
theorem only_no {tr : ExecTrace} (h : tr.Reachable transition) {a : Action} {i : Nat}
    (hi : ActionAt tr i (LAction.user a)) : a = Action.NoA ∨ a = Action.NoB := by
  obtain ⟨r, σ, b, hr, -, ha, -⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl
  · exact .inl (by simpa [testnoA] using ha)
  · exact .inr (by simpa [testnoB] using ha)

theorem reachA_proof : ¬ reachA := fun ⟨_, h, _, _, _, hi⟩ => by simpa using only_no h hi

theorem reachB_proof : ¬ reachB := fun ⟨_, h, _, _, _, hi⟩ => by simpa using only_no h hi

theorem reachC_proof : ¬ reachC := fun ⟨_, h, _, _, _, hi⟩ => by simpa using only_no h hi

theorem reachDorC_proof : ¬ reachDorC := fun ⟨_, h, _, _, _, hi⟩ => by simpa using only_no h hi

theorem reachDandC_proof : ¬ reachDandC := fun ⟨_, h, _, _, _, hi⟩ => by simpa using only_no h hi

end define
