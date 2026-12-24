import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem missing_retained_anchor_requires_missing_snapshot_and_policy.proof : missing_retained_anchor_requires_missing_snapshot_and_policy := by
  intro tr admissible θ _ run _ group _ branch _ anchor _ time_i event0
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior0, xs0, built0, ⟨occurred0, same0⟩, earlier0⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"PolicyLoaded", false, [.arg 0, .arg 1]⟩ ⟨"MissingRetainedAnchor", false, [.arg 0, .arg 1]⟩
      [⟨"MissingAnchorInput", false, [.arg 0, .arg 1]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls group]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs0 0), cls (xs0 1)] = some [cls run, cls group] at same0
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same0
  obtain ⟨h0_0, h0_1⟩ := same0
  change tr.actionOccursAt ⟨"PolicyLoaded", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2)]⟩ prior0 at occurred0
  rw [h0_0, h0_1] at occurred0
  obtain ⟨prior1, xs1, built1, ⟨occurred1, same1⟩, earlier1⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"RetainedAnchorMissing", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"MissingRetainedAnchor", false, [.arg 0, .arg 1, .arg 3]⟩
      [⟨"MissingAnchorInput", false, [.arg 0, .arg 1, .arg 3]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls group, cls anchor]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs1 0), cls (xs1 1), cls (xs1 2)] = some [cls run, cls group, cls anchor] at same1
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same1
  obtain ⟨h1_0, h1_1, h1_2⟩ := same1
  change tr.actionOccursAt ⟨"RetainedAnchorMissing", false, [cls (xs1 0), cls (xs1 1), cls (xs1 2)]⟩ prior1 at occurred1
  rw [h1_0, h1_1, h1_2] at occurred1
  obtain ⟨prior2, xs2, built2, ⟨occurred2, same2⟩, earlier2⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"CandidateNeedsRetainedAnchor", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩ ⟨"MissingRetainedAnchor", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩
      [⟨"MissingAnchorInput", false, [.arg 0, .arg 1, .arg 2, .arg 3]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls group, cls branch, cls anchor]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs2 0), cls (xs2 1), cls (xs2 2), cls (xs2 3)] = some [cls run, cls group, cls branch, cls anchor] at same2
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same2
  obtain ⟨h2_0, h2_1, h2_2, h2_3⟩ := same2
  change tr.actionOccursAt ⟨"CandidateNeedsRetainedAnchor", false, [cls (xs2 0), cls (xs2 1), cls (xs2 2), cls (xs2 3)]⟩ prior2 at occurred2
  rw [h2_0, h2_1, h2_2, h2_3] at occurred2
  exact ⟨(xs0 2), built0 2, prior0, prior1, prior2, occurred0, occurred1, occurred2⟩

#tamarin_check_axioms missing_retained_anchor_requires_missing_snapshot_and_policy.proof
end distributed_convergence_v0
