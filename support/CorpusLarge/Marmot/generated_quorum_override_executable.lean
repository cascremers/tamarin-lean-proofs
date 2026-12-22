import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.generated_quorum_override_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Generated_Family_QuorumOverride
    namedStep 9 (by decide) { fresh := [("run", 0)] },
    -- Derive_Better_By_Quorum_Tie
    namedStep 27 (by decide) { messages := [("committer_l", .pub "c7769746868656c64"),
        ("committer_w", .pub "c6f6e6c696e65"),
        ("digest_l", .pub "g00"),
        ("digest_w", .pub "gff"),
        ("effective", .pub "d5"),
        ("loser", .pub "withheld"),
        ("priority_l", .pub "p1"),
        ("priority_w", .pub "p1"),
        ("raw_l", .pub "d5"),
        ("raw_w", .pub "d3"),
        ("run", .fresh 0),
        ("winner", .pub "online"),
        ("witness_l", .pub "w0"),
        ("witness_w", .pub "w6")] },
    -- Select_Left
    namedStep 51 (by decide) { messages := [("client", .pub "alice"),
        ("left", .pub "online"),
        ("reason", .pub "quorum_tie"),
        ("right", .pub "withheld"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.generated_quorum_override_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 4, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.head _))
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.generated_quorum_override_executable
