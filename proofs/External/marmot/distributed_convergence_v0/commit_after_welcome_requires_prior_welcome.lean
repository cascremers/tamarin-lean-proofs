import External.marmot.distributed_convergence_v0.Theory
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.Replay.Kernel

namespace distributed_convergence_v0
open Tamarin.Semantics CausalPredecessor

theorem commit_after_welcome_requires_prior_welcome.proof : commit_after_welcome_requires_prior_welcome := by
  intro tr admissible θ _ run _ group _ client _ commit _ source_epoch _ post_epoch _ time_i event
  let cls (m : Msg FV PV) := m.cls distributed_convergence_v0.deep.sig.equations
  obtain ⟨prior, xs, built, ⟨occurred, same⟩, earlier⟩ :=
    priorArguments distributed_convergence_v0.deep ⟨"WelcomeAccepted", false, some [0, 1, 2, 4, 5]⟩ ⟨"AlreadyAtEpochAfterWelcome", false, some [0, 1, 2, 3, 5]⟩
      [⟨"CommitAlreadyRepresentedByWelcomeState", true, some [0, 1, 2, 3, 5]⟩] 6
      (by decide +kernel) (by decide +kernel)
      (by intro enabled; first | contradiction | intro n; exact ⟨rfl, rfl⟩)
      admissible.1 event (k := [cls run, cls group, cls client, cls commit, cls post_epoch]) rfl
  change some [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 4), cls (xs 5)] = some [cls run, cls group, cls client, cls commit, cls post_epoch] at same
  simp only [Option.some.injEq, List.cons.injEq, and_true] at same
  obtain ⟨h0, h1, h2, h3, h4⟩ := same
  change tr.actionOccursAt ⟨"WelcomeAccepted", false, [cls (xs 0), cls (xs 1), cls (xs 2), cls (xs 3), cls (xs 4), cls (xs 5)]⟩ prior at occurred
  rw [h0, h1, h2, h3, h4] at occurred
  exact ⟨xs 3, built 3, prior, occurred, earlier⟩

#tamarin_check_axioms commit_after_welcome_requires_prior_welcome.proof
end distributed_convergence_v0
