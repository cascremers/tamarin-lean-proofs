import CorpusLarge.Marmot.Trace

namespace distributed_convergence_v0.generated_witness_priority_executable

open Tamarin.Semantics GroundExecution
open distributed_convergence_v0

private def witness : List (Application distributed_convergence_v0.deep) :=
  [ -- Init_Generated_Family_WitnessPriority
    namedStep 12 (by decide) { fresh := [("run", 0)] },
    -- Derive_Better_By_Witness_Score_Tie
    namedStep 28 (by decide) { messages := [("committer_l", .pub "c7175696574"),
        ("committer_w", .pub "c636861747479"),
        ("digest_l", .pub "g00"),
        ("digest_w", .pub "gff"),
        ("effective", .pub "d2"),
        ("loser", .pub "quiet"),
        ("priority_l", .pub "p1"),
        ("priority_w", .pub "p1"),
        ("quorum", .pub "qno"),
        ("raw_l", .pub "d2"),
        ("raw_w", .pub "d2"),
        ("run", .fresh 0),
        ("winner", .pub "chatty"),
        ("witness_l", .pub "w1"),
        ("witness_w", .pub "w3")] },
    -- Select_Left
    namedStep 51 (by decide) { messages := [("client", .pub "alice"),
        ("left", .pub "chatty"),
        ("reason", .pub "witness_score_tie"),
        ("right", .pub "quiet"),
        ("run", .fresh 0)] } ]

theorem proof : distributed_convergence_v0.generated_witness_priority_executable := by
  refine ⟨_, admissibleScenario witness (by decide +kernel) (by decide +kernel), ?_⟩
  intro θ _
  refine ⟨.fresh 0, Msg.Built.fresh 0, 2, 4, ?_, ?_⟩
  · refine ⟨2, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.tail _ (.head _))
  · refine ⟨4, rfl, ⟨by decide, by decide⟩, ?_⟩
    exact (.head _)

#tamarin_check_axioms proof

end distributed_convergence_v0.generated_witness_priority_executable
