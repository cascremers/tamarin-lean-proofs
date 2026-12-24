import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.generated_depth_priority_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Generated_Family_DepthPriority
    namedStep 11 (by decide) { fresh := [("run", 0)] },
    -- Derive_Better_By_Effective_Depth
    namedStep 26 (by decide) { messages := [("committer_l", .pub "c636861747479"),
        ("committer_w", .pub "c64656570"),
        ("digest_l", .pub "g00"),
        ("digest_w", .pub "gff"),
        ("effective_l", .pub "d3"),
        ("effective_w", .pub "d4"),
        ("loser", .pub "chatty"),
        ("priority_l", .pub "p1"),
        ("priority_w", .pub "p1"),
        ("quorum_l", .pub "qno"),
        ("quorum_w", .pub "qno"),
        ("raw_l", .pub "d3"),
        ("raw_w", .pub "d4"),
        ("run", .fresh 0),
        ("winner", .pub "deep"),
        ("witness_l", .pub "w3"),
        ("witness_w", .pub "w0")] },
    -- Select_Left
    namedStep 51 (by decide) { messages := [("client", .pub "alice"),
        ("left", .pub "deep"),
        ("reason", .pub "effective_depth"),
        ("right", .pub "chatty"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.generated_depth_priority_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 4, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.head _))
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.generated_depth_priority_executable
