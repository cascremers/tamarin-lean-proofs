import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.outbound_queue_release_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Outbound_While_Syncing
    namedStep 5 (by decide) { fresh := [("run", 0)] },
    -- Queue_Outbound_While_Syncing
    namedStep 32 (by decide) { messages := [("client", .pub "alice"),
        ("intent", .pub "app_msg"),
        ("run", .fresh 0)] },
    -- Release_Queued_Outbound_When_Settled
    namedStep 33 (by decide) { messages := [("client", .pub "alice"),
        ("intent", .pub "app_msg"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.outbound_queue_release_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 3, 4, ?_, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨3, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.head _))

#tamarin_check_axioms proof

end distributed_convergence_v0.outbound_queue_release_executable
