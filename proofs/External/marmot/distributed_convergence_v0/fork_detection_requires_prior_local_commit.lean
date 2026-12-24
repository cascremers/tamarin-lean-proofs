import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem fork_detection_requires_prior_local_commit.proof : fork_detection_requires_prior_local_commit := by
  intro tr admissible θ _ run _ group _ client _ commit _ source_epoch _ post_epoch _ time_i event
  let cls (m : Msg FV PV) := m.cls distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments distributed_convergence_v0.deep ⟨"LocalCommitFromEpoch", false, some [0, 1, 2, 3]⟩ ⟨"ForkDetected", false, some [0, 1, 2, 4]⟩
      [⟨"ClientCommittedFromState", true, some [0, 1, 2, 3]⟩] 4
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls run, cls group, cls client, cls source_epoch]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)] = some [cls run, cls group, cls client, cls source_epoch] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3⟩ := same
  change tr.actionOccursAt ⟨"LocalCommitFromEpoch", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3)]⟩ prior at occurred
  rw [h0, h1, h2, h3] at occurred
  exact ⟨prior, occurred⟩

#tamarin_check_axioms fork_detection_requires_prior_local_commit.proof
end distributed_convergence_v0
