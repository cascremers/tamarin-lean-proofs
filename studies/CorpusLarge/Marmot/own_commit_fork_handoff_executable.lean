import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.own_commit_fork_handoff_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Own_Commit_Fork_Handoff
    namedStep 21 (by decide) { fresh := [("run", 0)] },
    -- Detect_Fork_On_Own_Stale_Commit
    namedStep 42 (by decide) { messages := [("branch", .pub "foreign_branch"),
        ("client", .pub "alice"),
        ("commit", .pub "foreign_commit"),
        ("group", .pub "group"),
        ("post_epoch", .pub "e2"),
        ("run", .fresh 0),
        ("source_epoch", .pub "e1")] } ]

theorem proof : distributed_convergence_v0.own_commit_fork_handoff_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 3, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨3, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.own_commit_fork_handoff_executable
