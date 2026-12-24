import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem beyond_anchor_invalidation_requires_source_before_anchor.proof : beyond_anchor_invalidation_requires_source_before_anchor := by
  intro tr admissible θ _ run _ group _ branch _ anchor _ time_i event0
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior0, xs0, built0, ⟨occurred0, same0⟩, earlier0⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"PolicyLoaded", false, [.arg 0, .arg 1]⟩ ⟨"InvalidatedBeyondAnchor", false, [.arg 0, .arg 1]⟩
      [⟨"BeyondAnchorInput", false, [.arg 0, .arg 1]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls group]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs0 0), cls (xs0 1)] = some [cls run, cls group] at same0
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same0
  obtain ⟨h0_0, h0_1⟩ := same0
  change tr.actionOccursAt ⟨"PolicyLoaded", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2)]⟩ prior0 at occurred0
  rw [h0_0, h0_1] at occurred0
  obtain ⟨prior1, xs1, built1, ⟨occurred1, same1⟩, earlier1⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"RetainedAnchor", false, [.arg 0, .arg 1]⟩ ⟨"InvalidatedBeyondAnchor", false, [.arg 0, .arg 3]⟩
      [⟨"BeyondAnchorInput", false, [.arg 0, .arg 3]⟩] 2
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls anchor]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs1 0), cls (xs1 1)] = some [cls run, cls anchor] at same1
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same1
  obtain ⟨h1_0, h1_1⟩ := same1
  change tr.actionOccursAt ⟨"RetainedAnchor", false, [cls (xs1 0), cls (xs1 1)]⟩ prior1 at occurred1
  rw [h1_0, h1_1] at occurred1
  obtain ⟨prior2, xs2, built2, ⟨occurred2, same2⟩, earlier2⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"SourceEpochBeforeAnchor", false, [.arg 0, .arg 1, .arg 3]⟩ ⟨"InvalidatedBeyondAnchor", false, [.arg 0, .arg 2, .arg 3]⟩
      [⟨"BeyondAnchorInput", false, [.arg 0, .arg 2, .arg 3]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls branch, cls anchor]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs2 0), cls (xs2 1), cls (xs2 3)] = some [cls run, cls branch, cls anchor] at same2
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same2
  obtain ⟨h2_0, h2_1, h2_2⟩ := same2
  change tr.actionOccursAt ⟨"SourceEpochBeforeAnchor", false, [cls (xs2 0), cls (xs2 1), cls (xs2 2), cls (xs2 3)]⟩ prior2 at occurred2
  rw [h2_0, h2_1, h2_2] at occurred2
  exact ⟨(xs0 2), built0 2, (xs2 2), built2 2, prior0, prior1, prior2, occurred0, occurred1, occurred2⟩

#tamarin_check_axioms beyond_anchor_invalidation_requires_source_before_anchor.proof
end distributed_convergence_v0
