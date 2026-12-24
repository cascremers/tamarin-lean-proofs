import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.TermProjection
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem settled_publish_requires_lifecycle_stable_state.proof : settled_publish_requires_lifecycle_stable_state := by
  intro tr admissible θ _ run _ client _ intent _ time_i event0
  let cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior0, xs0, built0, ⟨occurred0, same0⟩, earlier0⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"OutboundWanted", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"PublishedOutbound", false, [.arg 0, .arg 1, .arg 2]⟩
      [⟨"OutboundIntent", false, [.arg 0, .arg 1, .arg 2]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls client, cls intent]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs0 0), cls (xs0 1), cls (xs0 2)] = some [cls run, cls client, cls intent] at same0
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same0
  obtain ⟨h0_0, h0_1, h0_2⟩ := same0
  change tr.actionOccursAt ⟨"OutboundWanted", false, [cls (xs0 0), cls (xs0 1), cls (xs0 2)]⟩ prior0 at occurred0
  rw [h0_0, h0_1, h0_2] at occurred0
  obtain ⟨prior1, xs1, built1, ⟨occurred1, same1⟩, earlier1⟩ :=
    priorTermArguments distributed_convergence_v0.deep ⟨"ConvergenceStatus", false, [.arg 0, .arg 1, .arg 2]⟩ ⟨"PublishedOutbound", false, [.arg 0, .arg 1, .pub "settled"]⟩
      [⟨"StableState", false, [.arg 0, .arg 1, .pub "settled"]⟩] 3
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event0 (k := [cls run, cls client, cls (.pub "settled".toUTF8)]) (by first | rfl | simp only [cls, Msg.cls_app, List.map_cons, List.map_nil]; rfl)
  change some [cls (xs1 0), cls (xs1 1), cls (xs1 2)] = some [cls run, cls client, cls (.pub "settled".toUTF8)] at same1
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same1
  obtain ⟨h1_0, h1_1, h1_2⟩ := same1
  change tr.actionOccursAt ⟨"ConvergenceStatus", false, [cls (xs1 0), cls (xs1 1), cls (xs1 2)]⟩ prior1 at occurred1
  rw [h1_0, h1_1, h1_2] at occurred1
  exact ⟨prior0, prior1, occurred0, occurred1⟩

#tamarin_check_axioms settled_publish_requires_lifecycle_stable_state.proof
end distributed_convergence_v0
