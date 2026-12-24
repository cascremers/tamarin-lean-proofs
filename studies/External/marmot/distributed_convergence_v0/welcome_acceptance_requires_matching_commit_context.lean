import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem welcome_acceptance_requires_matching_commit_context.proof : welcome_acceptance_requires_matching_commit_context := by
  intro tr admissible θ _ run _ group _ client _ welcome _ commit _ post_epoch _ time_i event
  let cls (m : Msg FV PV) := m.cls distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments distributed_convergence_v0.deep ⟨"WelcomeForCommit", false, some [0, 1, 2, 3, 6, 7]⟩ ⟨"WelcomeAccepted", false, some [0, 1, 3, 4, 5, 2]⟩
      [⟨"WelcomeForCommitState", true, some [0, 1, 2, 3, 6, 7]⟩] 8
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls run, cls group, cls welcome, cls commit, cls post_epoch, cls client]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 6), cls (xs 7)] = some [cls run, cls group, cls welcome, cls commit, cls post_epoch, cls client] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := same
  change tr.actionOccursAt ⟨"WelcomeForCommit", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5), cls (xs 6), cls (xs 7)]⟩ prior at occurred
  rw [h0, h1, h2, h3, h4, h5] at occurred
  exact ⟨xs 4, built 4, xs 5, built 5, prior, occurred⟩

#tamarin_check_axioms welcome_acceptance_requires_matching_commit_context.proof
end distributed_convergence_v0
