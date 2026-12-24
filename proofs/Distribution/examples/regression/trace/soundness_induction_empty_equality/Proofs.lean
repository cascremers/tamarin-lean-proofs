/-
  Design document §16 (D70): `true_direct`, `true_induction`, `action_conjunction` and `action_conjunction_induction`: `B` is only logged as `B('a')`, `C` only as `C('b')` of `examples/regression/trace/soundness-induction-empty-equality.spthy`, without hypotheses; and the negation of the exists-trace lemma `impossible`, which Tamarin falsifies.
-/
import Distribution.examples.regression.trace.soundness_induction_empty_equality.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace SoundnessInductionEmptyEquality

#tamarin_disjointness

theorem b_a {tr : ExecTrace} (h : tr.Reachable transition) {x : Bytes} {i : Nat}
    (hi : ActionAt tr i (LAction.user (Action.B x))) : x = pub "a" := by
  obtain ⟨r, σ, b, hr, -, ha, -⟩ := action_siblings trace_disjoint h hi
  rcases mem_rules hr with rfl | rfl | rfl
  · simp [Receive] at ha
  · simpa [Fixed] using ha
  · simp [OtherFixed] at ha

theorem c_b {tr : ExecTrace} (h : tr.Reachable transition) {y : Bytes} {j : Nat}
    (hj : ActionAt tr j (LAction.user (Action.C y))) : y = pub "b" := by
  obtain ⟨r, σ, b, hr, -, ha, -⟩ := action_siblings trace_disjoint h hj
  rcases mem_rules hr with rfl | rfl | rfl
  · simp [Receive] at ha
  · simp [Fixed] at ha
  · simpa [OtherFixed] using ha

theorem true_direct_proof : true_direct := fun _ h _ _ => ⟨fun _ hx => hx, fun _ _ hi => b_a h hi⟩

theorem true_induction_proof : true_induction := fun _ h _ _ => ⟨fun _ hx => hx, fun _ _ hi => b_a h hi⟩

theorem action_conjunction_proof : action_conjunction :=
  fun _ h _ _ => ⟨fun _ _ hi => b_a h hi, fun _ _ hj => c_b h hj⟩

theorem action_conjunction_induction_proof : action_conjunction_induction :=
  fun _ h _ _ => ⟨fun _ _ hi => b_a h hi, fun _ _ hj => c_b h hj⟩

/-- The exists-trace lemma `impossible`, which Tamarin falsifies: the first disjunct is
    contradictory, and `B(x)` has `x = 'a'`. -/
theorem impossible_proof : ¬ impossible := by
  rintro ⟨_, h, -, -, ⟨_, hx, hnx⟩ | ⟨_, _, hi, hnx⟩⟩
  · exact hnx hx
  · exact hnx (b_a h hi)

end SoundnessInductionEmptyEquality
