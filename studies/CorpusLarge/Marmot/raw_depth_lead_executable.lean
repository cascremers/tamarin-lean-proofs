import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.raw_depth_lead_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Raw_Depth_Lead
    namedStep 1 (by decide) { fresh := [("run", 0)] },
    -- Derive_Better_By_Effective_Depth
    namedStep 26 (by decide) { messages := [("committer_l", .pub "c00"),
        ("committer_w", .pub "c00"),
        ("digest_l", .pub "gff"),
        ("digest_w", .pub "g00"),
        ("effective_l", .pub "d5"),
        ("effective_w", .pub "d6"),
        ("loser", .pub "online"),
        ("priority_l", .pub "p1"),
        ("priority_w", .pub "p1"),
        ("quorum_l", .pub "qyes"),
        ("quorum_w", .pub "qno"),
        ("raw_l", .pub "d3"),
        ("raw_w", .pub "d6"),
        ("run", .fresh 0),
        ("winner", .pub "withheld"),
        ("witness_l", .pub "w6"),
        ("witness_w", .pub "w0")] },
    -- Select_Right
    namedStep 52 (by decide) { messages := [("client", .pub "alice"),
        ("left", .pub "online"),
        ("reason", .pub "effective_depth"),
        ("right", .pub "withheld"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.raw_depth_lead_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 4, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.raw_depth_lead_executable
