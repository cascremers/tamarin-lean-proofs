import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.welcome_before_commit_handoff_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Welcome_Before_Commit_Handoff
    namedStep 20 (by decide) { fresh := [("run", 0)] },
    -- Accept_Welcome_For_Post_Commit_Epoch
    namedStep 40 (by decide) { messages := [("branch", .pub "invite_branch"),
        ("client", .pub "carol"),
        ("commit", .pub "invite_commit"),
        ("group", .pub "group"),
        ("post_epoch", .pub "e2"),
        ("run", .fresh 0),
        ("source_epoch", .pub "e1"),
        ("welcome", .pub "carol_welcome")] },
    -- Accept_Welcome_For_Post_Commit_Epoch
    namedStep 40 (by decide) { messages := [("branch", .pub "invite_branch"),
        ("client", .pub "carol"),
        ("commit", .pub "invite_commit"),
        ("group", .pub "group"),
        ("post_epoch", .pub "e2"),
        ("run", .fresh 0),
        ("source_epoch", .pub "e1"),
        ("welcome", .pub "carol_welcome")] },
    -- Accept_Welcome_For_Post_Commit_Epoch
    namedStep 40 (by decide) { messages := [("branch", .pub "invite_branch"),
        ("client", .pub "carol"),
        ("commit", .pub "invite_commit"),
        ("group", .pub "group"),
        ("post_epoch", .pub "e2"),
        ("run", .fresh 0),
        ("source_epoch", .pub "e1"),
        ("welcome", .pub "carol_welcome")] },
    -- Classify_Matching_Commit_After_Welcome
    namedStep 41 (by decide) { messages := [("branch", .pub "invite_branch"),
        ("client", .pub "carol"),
        ("commit", .pub "invite_commit"),
        ("group", .pub "group"),
        ("post_epoch", .pub "e2"),
        ("run", .fresh 0),
        ("source_epoch", .pub "e1")] },
    -- Accept_Welcome_For_Post_Commit_Epoch
    namedStep 40 (by decide) { messages := [("branch", .pub "invite_branch"),
        ("client", .pub "carol"),
        ("commit", .pub "invite_commit"),
        ("group", .pub "group"),
        ("post_epoch", .pub "e2"),
        ("run", .fresh 0),
        ("source_epoch", .pub "e1"),
        ("welcome", .pub "carol_welcome")] },
    -- Accept_Welcome_For_Post_Commit_Epoch
    namedStep 40 (by decide) { messages := [("branch", .pub "invite_branch"),
        ("client", .pub "carol"),
        ("commit", .pub "invite_commit"),
        ("group", .pub "group"),
        ("post_epoch", .pub "e2"),
        ("run", .fresh 0),
        ("source_epoch", .pub "e1"),
        ("welcome", .pub "carol_welcome")] },
    -- Classify_Matching_Commit_After_Welcome
    namedStep 41 (by decide) { messages := [("branch", .pub "invite_branch"),
        ("client", .pub "carol"),
        ("commit", .pub "invite_commit"),
        ("group", .pub "group"),
        ("post_epoch", .pub "e2"),
        ("run", .fresh 0),
        ("source_epoch", .pub "e1")] } ]

theorem proof : distributed_convergence_v0.welcome_before_commit_handoff_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 3, 6, 6, ?_, ?_, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨3, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨6, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.head _))
  · refine ⟨6, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.tail _ (.head _)))

#tamarin_check_axioms proof

end distributed_convergence_v0.welcome_before_commit_handoff_executable
