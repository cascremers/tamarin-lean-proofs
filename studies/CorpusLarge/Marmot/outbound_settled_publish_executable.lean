import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.outbound_settled_publish_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Outbound_While_Settled
    namedStep 6 (by decide) { fresh := [("run", 0)] },
    -- Publish_Outbound_When_Stable
    namedStep 34 (by decide) { messages := [("client", .pub "alice"),
        ("intent", .pub "app_msg"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.outbound_settled_publish_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 3, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨3, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.outbound_settled_publish_executable
